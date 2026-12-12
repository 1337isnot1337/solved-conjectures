#!/bin/bash
set -e -o pipefail
function download_pages {
  gh api --paginate "repos/$R/$1" | jq -s 'add' > "$W/$2.new" && mv "$W/$2.new" "$W/$2.json" && echo "$2 $(jq length $W/$2.json)"
}
download_pages 'issues?state=open&per_page=100' open &
download_pages 'pulls?state=open&per_page=100' prs &
download_pages 'issues/156/comments?per_page=100' 156 &
wait
