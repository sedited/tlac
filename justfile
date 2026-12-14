default:
    @just --list

fetch-tlc:
    ./fetch-tlc.sh

run specdir module config *cap:
    ./tlac.sh {{specdir}} {{module}} {{config}} {{cap}}

test:
    tests/run.sh && tests/max.sh && tests/library.sh && python3 tests/fuzz/repro.py

check: test build-cache order-oracle oracle nofast noreplay disk determinism
    tests/fuzz_rt.sh
    python3 tests/dump_dot.py
    tests/validate_traces.sh 100 1
    python3 tests/fuzz/fuzz.py 150 1 --parity --cross-mode --no-shrink --expect tests/fuzz/expected.tsv
    python3 tests/fuzz/fuzz.py 150 1000 --profile struct --parity --cross-mode --no-shrink --expect tests/fuzz/expected.tsv
    python3 tests/fuzz/fuzz.py 100 3000 --profile conformance --parity --cross-mode --no-shrink --expect tests/fuzz/expected.tsv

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
    tests/determinism.sh

fuzz n="200" seed="1" *args:
    python3 tests/fuzz/fuzz.py {{n}} {{seed}} {{args}}

mutation *mutants:
    tests/mutation/run.sh {{mutants}}

validate-traces n="200" seed="1" *args:
    tests/validate_traces.sh {{n}} {{seed}} {{args}}

bench *base:
    bench/run.sh {{base}}
