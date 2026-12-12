default:
    @just --list

fetch-tlc:
    ./fetch-tlc.sh

run specdir module config *cap:
    ./tlac.sh {{specdir}} {{module}} {{config}} {{cap}}

test:
    tests/run.sh && tests/max.sh && tests/library.sh

oracle:
    tests/oracle.sh

nofast:
    tests/nofast.sh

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
