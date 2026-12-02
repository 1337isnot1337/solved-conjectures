"""Regressions for formula loss at the Markdown and browser rendering stages."""

from subprocess import CalledProcessError, CompletedProcess
from unittest import TestCase, main
from unittest.mock import call, patch

from check_github_math import check_document, github_markdown


class GitHubMathTests(TestCase):
    @patch('check_github_math.github_markdown')
    def test_type_order_and_tex_reach_github(self, render):
        source = 'Write $`x<y`$.\n\n```math\nA=\\{a\\}\n```\n'
        inline = '<math-renderer class="js-inline-math">$x&amp;lt;y$</math-renderer>'
        display = r'<math-renderer class="js-display-math">$$A=\{a\}$$</math-renderer>'
        render.return_value = inline + display
        self.assertIsNone(check_document(source))
        for broken in (inline, display + inline, inline + display.replace(r'\{', '{')):
            with self.subTest(broken=broken):
                render.return_value = broken
                self.assertIn('formula', check_document(source))

    def test_browser_rejections_in_recognized_math(self):
        for tex in (r'\operatorname{Var}(X)', r'\begin{aligned}x&=y\tag{2}\end{aligned}', 'x<y'):
            with self.subTest(tex=tex):
                self.assertIsNotNone(check_document(f'```math\n{tex}\n```\n'))
        self.assertIsNone(check_document(r'Literal example: `\operatorname{Var}`.'))


class GitHubRetryTests(TestCase):
    html = '<p>first</p>\n\n<p>second</p>\n'

    def setUp(self):
        self.run = self.enterContext(patch('check_github_math.subprocess.run'))
        self.sleep = self.enterContext(patch('check_github_math.time.sleep'))
        self.enterContext(patch('check_github_math.time.time', return_value=1000.7))
        self.enterContext(patch('check_github_math.MIN_INTERVAL', 0))
        self.success = CompletedProcess([], 0, 'HTTP/2.0 200 OK\nContent-Type: text/html\n\n' + self.html, '')

    def test_primary_hourly_reset_and_exact_rendered_body(self):
        # stdout models the universal newlines from subprocess.run(text=True).
        headers = 'HTTP/2.0 403 Forbidden\nx-ratelimit-remaining: 0\nx-ratelimit-reset: 4000\nRetry-After: 20'
        self.run.side_effect = [CompletedProcess([], 1, headers + '\n\n{}', 'gh: API rate limit exceeded'), self.success]
        self.assertEqual(github_markdown('x'), self.html)
        self.sleep.assert_called_once_with(3001)
        self.assertEqual(self.run.call_args_list[0], self.run.call_args_list[1])
        self.assertIn('--include', self.run.call_args.args[0])

    def test_retry_after_without_waiting_for_unexhausted_quota(self):
        headers = 'HTTP/2.0 429 Too Many Requests\nRetry-After: 75\nX-RateLimit-Remaining: 37\nX-RateLimit-Reset: 4000'
        self.run.side_effect = [CompletedProcess([], 1, headers + '\n\n{}', ''), self.success]
        self.assertEqual(github_markdown('x'), self.html)
        self.sleep.assert_called_once_with(75)

    def test_secondary_backoff_is_bounded(self):
        response = 'HTTP/2.0 403 Forbidden\nX-RateLimit-Remaining: 100\n\n{"message":"secondary rate limit"}'
        self.run.return_value = CompletedProcess([], 1, response, '')
        with self.assertRaises(CalledProcessError):
            github_markdown('x')
        self.assertEqual(self.sleep.call_args_list, [call(60), call(120), call(240), call(480)])
        self.assertEqual(self.run.call_count, 5)

    def test_other_errors_fail_immediately(self):
        for status, message in [('403 Forbidden', 'Resource not accessible by integration'), ('404 Not Found', 'Not Found')]:
            with self.subTest(status=status):
                self.run.return_value = CompletedProcess([], 1, f'HTTP/2.0 {status}\n\n{{}}', message)
                with self.assertRaises(CalledProcessError) as error:
                    github_markdown('x')
                self.assertEqual(error.exception.stderr, message)
        self.sleep.assert_not_called()


if __name__ == '__main__':
    main()
