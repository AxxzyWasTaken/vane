# Core device evidence

Device runs that compare the core machine model (`Vane/Spec/Machine.lean`, run with
`vane sim-hwx`) against real hardware (`vane-runner run --output-out`), byte for byte.
Rows are added by the hardware side. Each row records the SHA-256 of `Vane/Spec/Machine.lean`
the run was checked against; `lean-guard evidence` fails when any row's SHA-256 differs from
the current file, so changing the model invalidates its evidence. When the model is extended,
every stored device output is compared again with the new model before its row is updated.

| Spec file SHA-256 | Suite | Device | Kernel | Result |
| --- | --- | --- | --- | --- |
| `228bdefaced6c52577af36ec818e743d189ffff0a2341cf9c11ac9ff5dbd83f8` | PE `abs`/`square`, 12 shapes (`1x1x1` to `16x64x64`, `W` up to 4096, `C` up to 512), random and edge-value inputs, 48 programs; every tiling `k = 9` direct, staged and smaller `k` not exercised | M4 Air (H16) | `7.3.0-air-m4-dc7718206cdb` | 48/48 byte-identical (probe of 2026-11-29) |
| `228bdefaced6c52577af36ec818e743d189ffff0a2341cf9c11ac9ff5dbd83f8` | same suite compiled for H17 | M5 Air (H17) | `7.3.0-air-m5-eb6d9ec180e8` | 48/48 byte-identical (probe of 2026-11-29) |
| `228bdefaced6c52577af36ec818e743d189ffff0a2341cf9c11ac9ff5dbd83f8` | PE `abs`/`square`, 10 shapes with `C` from 300 to 30000 (`4000x1x512` to `30000x2x65`), chosen so the default chooser picks `k = 5`, `6`, `7`, `8` and `9`, with tile height equal to `H` and below `H`; random and edge-value inputs, 40 programs; all direct, staged and override tilings not exercised | M4 Air (H16) | `7.3.0-air-m4-dc7718206cdb` | 40/40 byte-identical (probe of 2026-11-29) |
| `228bdefaced6c52577af36ec818e743d189ffff0a2341cf9c11ac9ff5dbd83f8` | same suite compiled for H17 | M5 Air (H17) | `7.3.0-air-m5-eb6d9ec180e8` | 40/40 byte-identical (probe of 2026-11-29) |
| `228bdefaced6c52577af36ec818e743d189ffff0a2341cf9c11ac9ff5dbd83f8` | PE rounding probe: `mul`, `add`, scalar `mul`/`div`/`add`, `linear` and chains with subnormal results or intermediates, `4x8x1024`, 28 programs | M4 Air (H16) | `7.3.0-air-m4-dc7718206cdb` | 28/28 byte-identical (probe of 2026-11-29) |
| `228bdefaced6c52577af36ec818e743d189ffff0a2341cf9c11ac9ff5dbd83f8` | same suite compiled for H17 | M5 Air (H17) | `7.3.0-air-m5-eb6d9ec180e8` | 28/28 byte-identical (probe of 2026-11-29) |
| `228bdefaced6c52577af36ec818e743d189ffff0a2341cf9c11ac9ff5dbd83f8` | PE two-source `add`/`sub`/`rsub`/`mul`/`max`/`min`, 14 broadcast patterns (including all 32x32 edge-value pairs), 84 programs, all `k = 8` direct with full-height tiles; one-source `linear`, chain and scalar forms, 26 constant sets, random and edge-value inputs, 52 programs | M4 Air (H16) | `7.3.0-air-m4-dc7718206cdb` | 136/136 byte-identical (probe of 2026-11-29) |
| `228bdefaced6c52577af36ec818e743d189ffff0a2341cf9c11ac9ff5dbd83f8` | same suite compiled for H17 | M5 Air (H17) | `7.3.0-air-m5-eb6d9ec180e8` | 136/136 byte-identical (probe of 2026-11-29) |
| `228bdefaced6c52577af36ec818e743d189ffff0a2341cf9c11ac9ff5dbd83f8` | PE chains whose intermediate leaves the fp16 range (up to about 2^33) before a later step scales it back, 14 constant sets, random and edge-value inputs, 28 programs | M4 Air (H16) | `7.3.0-air-m4-dc7718206cdb` | 28/28 byte-identical (probe of 2026-11-29) |
| `228bdefaced6c52577af36ec818e743d189ffff0a2341cf9c11ac9ff5dbd83f8` | same suite compiled for H17 | M5 Air (H17) | `7.3.0-air-m5-eb6d9ec180e8` | 28/28 byte-identical (probe of 2026-11-29) |
| `228bdefaced6c52577af36ec818e743d189ffff0a2341cf9c11ac9ff5dbd83f8` | PE chains with infinite and NaN constants (raw fp16 words through `compilePe`; the CLI rejects them), 36 constant sets on the 32 edge inputs, 36 programs | M4 Air (H16) | `7.3.0-air-m4-dc7718206cdb` | 36/36 byte-identical (probe of 2026-11-29) |
| `228bdefaced6c52577af36ec818e743d189ffff0a2341cf9c11ac9ff5dbd83f8` | same suite compiled for H17 | M5 Air (H17) | `7.3.0-air-m5-eb6d9ec180e8` | 36/36 byte-identical (probe of 2026-11-29) |
| `228bdefaced6c52577af36ec818e743d189ffff0a2341cf9c11ac9ff5dbd83f8` | PE two-source tiling classes: the six ops on 13 shape pairs chosen so the default chooser picks `k = 5`, `6`, `7` and `8`, tile heights below `H` (3 of 6, 17 of 40, 31 and 60 of 64) and equal to `H`, and a `1x1xW` source staged whole under a partial-height tile; 78 programs; the 12 `k = 5` programs use the staged result path, the rest are direct | M4 Air (H16) | `7.3.0-air-m4-dc7718206cdb` | 78/78 byte-identical (probe of 2026-11-29) |
| `228bdefaced6c52577af36ec818e743d189ffff0a2341cf9c11ac9ff5dbd83f8` | same suite compiled for H17; all 78 direct | M5 Air (H17) | `7.3.0-air-m5-eb6d9ec180e8` | 78/78 byte-identical (probe of 2026-11-29) |
