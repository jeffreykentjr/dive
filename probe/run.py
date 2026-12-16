"""Probe #1936: does validate-trace accept a step to a state Core cannot store?"""
import os, subprocess, sys
OUT = os.environ['FARM_OUT']; ROOT = os.getcwd()
os.environ['CARGO_TARGET_DIR'] = f'{ROOT}/target'
S = open(f'{OUT}/summary.txt', 'w')
def run(name, cmd, limit):
    with open(f'{OUT}/{name}.log', 'w') as f:
        try:
            c = subprocess.run(cmd, shell=True, cwd=ROOT, stdout=f, stderr=subprocess.STDOUT, timeout=limit).returncode
        except subprocess.TimeoutExpired:
            c = 'timeout'
    S.write(f'{name}: exit {c}\n'); S.flush()
    return c
if run('build', 'cargo build -q --release --locked -p dive-cli --bin dive', 2400) != 0:
    sys.exit(1)
D = f'{ROOT}/target/release/dive'
for cfg in ['inv', 'dead', 'live']:
    run(f'check-{cfg}', f'{D} check probe/Hole.tla --config probe/{cfg}.cfg --output json', 300)
for t, cfg in [('inv', 'inv'), ('dead', 'dead'), ('lasso', 'live'), ('stutter', 'live')]:
    run(f'validate-{t}', f'{D} validate-trace probe/Hole.tla --trace probe/{t}.json --config probe/{cfg}.cfg --output json', 300)
sys.exit(0)
