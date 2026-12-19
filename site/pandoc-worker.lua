-- Read one Markdown document or render one JSON document per request. Byte
-- counts let headings, literal newlines and UTF-8 pass through unescaped.
local reader = arg[1]
-- The CLI reads at 72 columns. Lua defaults to 80, changing pipe-table widths.
local columns = pandoc.ReaderOptions {columns = 72}
local options = pandoc.WriterOptions {html_math_method = 'mathml', wrap_text = 'none'}

for request in io.lines() do
  local mode, size = request:match('^(%a+) (%d+)$')
  size = assert(tonumber(size))
  local input = size == 0 and '' or assert(io.read(size))
  assert(#input == size)
  local output
  if mode == 'read' then
    output = pandoc.write(pandoc.read(input, reader, columns), 'json')
  else
    assert(mode == 'render')
    output = pandoc.write(pandoc.read(input, 'json'), 'html5', options)
  end
  io.stderr:flush()
  io.write(#output, '\n', output)
  io.flush()
end
