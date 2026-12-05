import LeanVerify.Correctness
namespace LeanVerify
def enclavex_kitInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (enclavex_kitMint enclavex_kitInit 2 (2 * enclavex_kitUnitCostWei)).isSome = true := by decide
example : enclavex_kitMint { enclavex_kitInit with locked := 2 } 1 enclavex_kitUnitCostWei = none := by decide
example : enclavex_kitAcceptOwner enclavex_kitInit 0 = none := by decide
end LeanVerify
