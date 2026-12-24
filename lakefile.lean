import Lake
open Lake DSL

package peelingOff where
  leanOptions := #[⟨`autoImplicit, false⟩]

require canon from git
  "https://github.com/formal-math-library/quantum-topology.git" @
  "4934c65b02a1a91fbdcd7ddc4a69bfd1e335ccbf" / "library"

@[default_target]
lean_lib PeelingOff
