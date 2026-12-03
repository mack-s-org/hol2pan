# Reproduce the translations

Run `make demo` in the repository root. Read each block of `build/demo.txt` in order. It contains the defining HOL equation, Pancake body and declaration equations, the generated semantic theorem, a source evaluation and the matching target model evaluation. All are HOL terms. The file ends with the boundary theorem for byte overflow.

| Function | Source operation | Concrete check |
|---|---|---|
| `bump8` | Wrapping 8-bit increment | 255 → 0 |
| `choose_word` | Unsigned conditional minimum | (11, 8) → 8 |
| `iterate4` | Four iterations of word addition | 2 → 14 |
| `iterate16` | Sixteen iterations of the same step | 2 → 50 |
| `read_be16` | Join high and low bytes into a 16-bit value | (0xAB, 0xCD) → 0xABCD |
| `advance` | At most four recursive increments while below 10 | 8 → 10 |
| `identity_word` | Return the word argument | 17 → 17 |

The universal statement `<function>_pan_wcet` covers the model states in its antecedent. The example runner supplies the exact clock bound and finite-map bindings for each test. It checks the source result and target return separately against a fixed expected value. The `read_be16` inputs are values supplied in two locals. Its result specifies the byte order without assuming an external memory layout.

To try a new function, copy the theory header and a supported definition into a new HOL theory. Use the same include paths as `examples/Holmakefile` and load `hol2panTransLib`. Call `translate_def` inside that theory. Inspect `#wcet_thm result`, `#body_def result` and `#decl_def result`. Translate any helper first and satisfy the named code-table lookups before using a caller theorem. The per-function output is an AST inside HOL. For each function, the demonstration stops at model evaluation. [Full source](releaseExamplesScript.sml) · [Formal premises](../docs/CONTRACT.md)

A complete [printed theorem transcript](certificates.txt) accompanies the source. Compare it with the freshly produced file using `cmp examples/certificates.txt build/demo.txt`.

## Extract a VLAN identifier using a generated helper

A VLAN tag control field contains a 12-bit identifier. Supply the two bytes of the control field in network order. The HOL definition calls `read_be16` and masks the result with `0x0FFFw`. The output is the raw field value. Tag detection, packet-buffer bounds and identifier admission are outside the definition. [Field representation and mask in Linux v6.12](https://github.com/torvalds/linux/blob/v6.12/include/linux/if_vlan.h#L27-L35) · [Identifier mask](https://github.com/torvalds/linux/blob/v6.12/include/linux/if_vlan.h#L67-L71)

Run `make verify` and inspect `build/packet-header.txt`. The example translates both functions. It constructs a Pancake state with the two byte locals, three clock ticks and the generated helper declaration installed under `read_be16`. `decoder_installed` proves that lookup returns the expected parameters, body and return shape. `vlan_identifier_returns` proves that the generated caller returns the encoded source value for every pair of input bytes in that state. All other fields of the initial state are arbitrary.

For bytes `BF FF`, HOL evaluation of the caller returns `0x0FFF`. Clearing only the code map makes the same body return the modeled `Error`. These checks exercise the helper lookup premise. This example ends at Pancake execution in HOL. [HOL definitions, generated translations and checks](packetHeaderScript.sml)
