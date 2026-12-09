# tlac

tlac compiles a TLA+ specification and a TLC configuration to a native checker. The spec is parsed and resolved by
TLC's own front end (`SpecProcessor`); tlac generates C from the resolved semantic tree and links it against a small
runtime. The checker gives TLC's verdicts and distinct state counts for invariants, action properties, deadlock and
temporal properties, and prints counterexamples in TLC's trace format.

Status: experimental. Checked against TLC on the models of
[bitcoin-core-formal-methods](https://github.com/sedited/bitcoin-core-formal-methods) and on the specs in `tests/`.
TLC remains the reference.

## Requirements

- JDK 21 or later
- a C compiler (`CC`, default `cc`)
- `tla2tools.jar` 1.7.4: `./fetch-tlc.sh` fetches it and checks its sha256, or set `TLA2TOOLS`

## Usage

    ./tlac.sh <specdir> <Module> <config> [cap s]
    just test
    just mutation [mutant...]

`<config>` names `<specdir>/<config>.cfg`. The generated checker and its output go to `out/tlac/<specdir name>/<config>/`
(`TLA_OUT` moves `out`). Builds are cached by the hash of the jar, tlac, the spec and the config. The last line printed
is `<config> | exit <code> | <verdict> | <distinct states> | trace <n> states | build <s> search <s>`. The exit code
is TLC's; 4 means refused, 5 a C compile error, 124 the time cap.

Vendored at `tools/tlac` of a repository with `models/<model>/specs`, the first argument may be a model name instead of
a directory, and `out` is the repository's `out`.

`tests/run.sh` runs every config in `tests/specs` and compares with `tests/expect.tsv`: TLC's verdict, distinct states
for passes and trace length for violations, or a refusal where tlac refuses the property. `tests/mutation/run.sh`
applies each mutant in `tests/mutation/muts.py` to a copy of tlac and reports whether `tests/run.sh` catches it.

## Modes

Exact mode, the default, stores every distinct state. `TLAC_FP=1` stores 128-bit SipHash fingerprints of canonical
states in memory and the BFS frontier and trace on disk; it prints the collision bound and is for safety properties
only. State variables whose `TypeOK` conjunct gives a finite type are packed into typed slots; the rest stay boxed.
`SYMMETRY` canonicalises states over the given permutations.

## Environment

- `TLAC_THREADS`: worker threads (default: all cores)
- `TLAC_FP=1`: fingerprint mode
- `TLAC_FP_KEY`: fixed fingerprint key (default: random per run)
- `TLAC_FP_DIR`: directory for the frontier and trace files in fingerprint mode (default: the config's `out` directory)
- `TLAC_MEMSTATS=1`: memory use per state
- `TLAC_COUNT=1`: build with operation counters
- `TLAC_BUILD_ONLY=1`: build the checker without running it
- `TLAC_SPECS`: spec directory, overriding the first argument
- `TLA2TOOLS`, `TLA_OUT`, `CC`

## Refused

tlac refuses, with exit code 4 and the reason, what it does not compile rather than guess: `CONSTRAINT`,
`ACTION_CONSTRAINT` and `VIEW`; module instances; `SYMMETRY` together with temporal properties; temporal properties
other than state predicates under `<>`, `[]`, `[]<>`, `<>[]`, `~>` and `[](P => <>Q)`; fairness under a non-constant
condition or in a disjunction; standard-module operators it does not implement; integers outside TLC's 32-bit range in
literals; and some higher-order, recursive and multi-binder forms. Temporal properties in `TLAC_FP=1` mode are refused.
