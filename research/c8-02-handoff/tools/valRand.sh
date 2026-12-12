set -o pipefail
export SAVE="$WORK/validation-$(git rev-parse --short HEAD)"; mkdir -p "$SAVE"
echo "$(date -u), $(git rev-parse HEAD), $(git rev-parse origin/main)" | tee "$SAVE/version"
python3 --version; python3 -c "import markdown_it; print(markdown_it.__version__)"; pandoc --version | head -1
checkstage() {
 local stage=$1; shift
 echo "start $stage $(date -u +%T)"; "$@" > "$SAVE/$stage.log" 2>&1; local e=$?
 echo "$e" > "$SAVE/$stage.rc"; echo "end $stage $e $(date -u +%T)"; tail -c 465 "$SAVE/$stage.log"; echo; return $e
}
checkstage diff git diff --check origin/main HEAD
checkstage readme python3 scripts/check_readme_verification.py
checkstage docs python3 scripts/check_lean_docs.py
checkstage github python3 scripts/check_github_math.py --changed-since origin/main
checkstage verify python3 -I -B "$L/check.py"
checkstage lists python3 -I -B "$L/check_lists.py"
checkstage random python3 -I -B "$L/random/check.py"
checkstage testsite python3 scripts/test_build_site.py
checkstage build python3 scripts/build_site.py --base-url https://itsdavis.com/solved-conjectures/ && checkstage site python3 scripts/check_site.py _site

for i in diff readme docs github verify lists random testsite build site; do echo "$i $(cat "$SAVE/$i.rc")"; done
git status --short
