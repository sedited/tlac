#!/usr/bin/env bash
V=v1.7.4
H=936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88
J=${1:-$(cd "$(dirname "$0")" && pwd)/tla2tools.jar}
[ -f "$J" ] || curl -fsSL -o "$J" "https://github.com/tlaplus/tlaplus/releases/download/$V/tla2tools.jar" || exit 1
echo "$H  $J" | sha256sum -c -
