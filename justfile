default:
    @just --list

fetch-tlc:
    ./fetch-tlc.sh

run specdir module config *cap:
    ./tlac.sh {{specdir}} {{module}} {{config}} {{cap}}

test:
    tests/run.sh && tests/det_tiebreak.sh && tests/max.sh && tests/work.sh && tests/library.sh && python3 tests/fuzz/repro.py

check:
    #!/usr/bin/env bash
    set -euo pipefail
    export TLAC_CACHE_MAX_BIN="${TLAC_CACHE_MAX_BIN:-4096}"
    {{just_executable()}} -f {{justfile()}} test
    {{just_executable()}} -f {{justfile()}} assert-lazy
    {{just_executable()}} -f {{justfile()}} build-cache
    {{just_executable()}} -f {{justfile()}} order-oracle
    {{just_executable()}} -f {{justfile()}} oracle
    {{just_executable()}} -f {{justfile()}} nofast
    {{just_executable()}} -f {{justfile()}} noreplay
    {{just_executable()}} -f {{justfile()}} disk
    {{just_executable()}} -f {{justfile()}} determinism
    tests/fuzz_rt.sh
    python3 tests/dump_dot.py
    tests/validate_traces.sh 100 1
    python3 tests/fuzz/fuzz.py 150 1 --parity --cross-mode --no-shrink --expect tests/fuzz/expected.tsv
    python3 tests/fuzz/fuzz.py 150 1000 --profile struct --parity --cross-mode --no-shrink --expect tests/fuzz/expected.tsv
    TLAC_ASSERT_LAZY=1 python3 tests/fuzz/fuzz.py 100 3000 --profile conformance --parity --cross-mode --no-shrink --expect tests/fuzz/expected.tsv

assert-lazy:
    tests/assert_lazy.sh

build-cache:
    tests/build_cache.sh

order-oracle seed="1" count="400":
    tests/order_oracle.sh {{seed}} {{count}}

oracle:
    tests/oracle.sh

nofast:
    tests/nofast.sh

noreplay:
    tests/noreplay.sh

disk:
    tests/disk.sh

determinism:
    tests/determinism.sh && tests/det_tiebreak.sh

work:
    tests/work.sh

fuzz n="200" seed="1" *args:
    python3 tests/fuzz/fuzz.py {{n}} {{seed}} {{args}}

mutation *mutants:
    tests/mutation/run.sh {{mutants}}

validate-traces n="200" seed="1" *args:
    tests/validate_traces.sh {{n}} {{seed}} {{args}}

bench *base:
    bench/run.sh {{base}}
