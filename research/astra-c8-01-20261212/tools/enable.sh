# Source once in a subshell after choosing Pandoc 3.x.
_sc_home=$(dirname "$(readlink -f "${BASH_SOURCE[0]}")")
if [ "$(readlink -f "$(type -P pandoc)")" = "$_sc_home/bin/pandoc" ]; then
  printf '%s\n' "Pandoc cache already enabled" >&2
  unset _sc_home
  return 0
fi
SC_PANDOC_REAL=$(readlink -f "$(type -P pandoc)") || return 1
if [[ ! -x $SC_PANDOC_REAL || ! -x $_sc_home/bin/pandoc || ! -d $_sc_home/data ]]; then
  echo "Missing Pandoc, cache wrapper or directory" >&2
  return 1
fi
SC_PANDOC_STAMP=$(python3 - "$SC_PANDOC_REAL" <<'PY'
import os,sys
st=os.stat(sys.argv[1])
print(st.st_dev,st.st_ino,st.st_size,*divmod(st.st_mtime_ns,10**9),*divmod(st.st_ctime_ns,10**9),sep=":")
PY
) || return 1
SC_PANDOC_SHA=$(sha256sum "$SC_PANDOC_REAL") || return 1
SC_PANDOC_SHA=${SC_PANDOC_SHA%% *}
SC_PANDOC_CACHE=$_sc_home/data
export SC_PANDOC_REAL SC_PANDOC_SHA SC_PANDOC_CACHE SC_PANDOC_STAMP
export PATH="$_sc_home/bin:$PATH"
unset _sc_home
