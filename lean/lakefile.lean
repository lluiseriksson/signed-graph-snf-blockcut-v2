import Lake
open Lake DSL

package «signed_graph_snf» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «SignedGraphSNF» where
  roots := #[`SignedGraphSNF]
