release_flag := if env_var_or_default("DEBUG", "0") == "1" { "" } else { "--release" }
release_text := if env_var_or_default("DEBUG", "0") == "1" { "debug" } else { "release" }
wasm_executor := env_var_or_default("ROLAND_WASM_EXECUTOR", "wasmtime")
test_runner := "target/release/roland-test-runner --cli target/" + release_text + "/rolandc-cli"

# Keep the runner optimized even when testing a debug compiler.
test_build := if release_text == "debug" {
   "cargo build --bin rolandc-cli && cargo build --release --bin roland-test-runner"
} else {
   "cargo build --release --bin rolandc-cli --bin roland-test-runner"
}

test path="tests/": _build-tests
   {{test_runner}} {{path}}
test_amd64 path="tests/": _build-tests
   {{test_runner}} {{path}} --amd64
test-overwrite: _build-tests
   {{test_runner}} tests/ --overwrite-error-files
_build-tests:
   {{test_build}}
samples:
   cargo run {{release_flag}} --bin rolandc-cli -- --wasm4 samples/wasm4/spunky/cart.rol
   cargo run {{release_flag}} --bin rolandc-cli -- --wasm4 samples/wasm4/endless-runner/cart.rol
   cargo run {{release_flag}} --bin rolandc-cli -- --microw8 samples/microw8/tunnel/tunnel.rol
   @echo "Samples OK!"
bump-deps:
   cargo update
   cd roland-vscode && npm update
   cd roland_site && npm update
scratch *args:
   cargo run {{release_flag}} --bin rolandc-cli -- scratch.rol {{args}}
   wasm2wat --no-check scratch.wasm > scratch.wat
   {{wasm_executor}} scratch.wasm
scratch_amd64 *args:
   cargo run {{release_flag}} --bin rolandc-cli -- scratch.rol {{args}} --target amd64 --preserve-intermediate-outputs && ./scratch
scratch_amd64_host *args:
   cargo run {{release_flag}} --bin rolandc-cli -- scratch.rol {{args}} --target amd64-host --preserve-intermediate-outputs && ./scratch
coverage:
   cargo clean
   RUSTFLAGS="-Cinstrument-coverage -Cstrip=none -Clink-dead-code -Cdebuginfo=2" cargo build --bin rolandc-cli
   cargo tarpaulin --skip-clean --implicit-test-threads --follow-exec --engine llvm --command build --bin roland-test-runner -o html -- {{justfile_directory()}}/tests/ --cli {{justfile_directory()}}/target/debug/rolandc-cli
   {{env_var_or_default("BROWSER", "firefox")}} "{{justfile_directory()}}/tarpaulin-report.html#rolandc/src"
[no-cd]
rolandc *args:
   cargo run {{release_flag}} --bin rolandc-cli -- {{args}}
[no-cd]
rolandc_dhat *args:
   cargo run --profile dhat --bin rolandc-cli --features dhat-heap -- {{args}}
[no-cd]
rolandc_flame *args:
   cargo flamegraph --profile dhat --freq 100000 --bin rolandc-cli -- {{args}}
[no-cd]
rolandc_samply *args:
   cargo build --profile dhat
   samply record -r 10000 {{justfile_directory()}}/target/dhat/rolandc-cli {{args}}
prepare-release kind="patch":
   cd roland-vscode && npm version {{kind}}
   cd roland_site && npm version {{kind}}
   cd rolandc_web/pkg && npm version {{kind}}
test-all: test_amd64 test
test-all-preserve-artifacts: _build-tests
   {{test_runner}} tests/ --amd64 --preserve-artifacts
   {{test_runner}} tests/ --preserve-artifacts
baseline: test-all-preserve-artifacts
   rm -rf tests_baseline/
   cp -r tests/ tests_baseline/
