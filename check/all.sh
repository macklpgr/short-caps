#!/bin/sh
# Runs both test programs and compares the output with output.txt. A few minutes on a busy machine. Needs Python 3 only.
cd "$(dirname "$0")" || exit 1
T=$(mktemp -d); trap 'rm -r "$T"' EXIT
{ python3 -B orders.py run 128 && python3 -B finite.py > "$T/f" && sed -e '/ s cpu$/d' -e 's/, [0-9.]* s cpu)/)/' "$T/f"; } > "$T/out" || { cat "$T/out"; echo FAILED; exit 1; }
cat "$T/out"
cmp "$T/out" output.txt && echo "all tests passed, output as expected"
