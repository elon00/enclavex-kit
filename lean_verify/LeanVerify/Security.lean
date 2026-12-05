import LeanVerify.Invariants
namespace LeanVerify
theorem enclavex_kit_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : enclavex_kitMint st amt val = none := by
  simp [enclavex_kitMint, hLock]

theorem enclavex_kit_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * enclavex_kitUnitCostWei) : enclavex_kitMint st amt val = none := by
  unfold enclavex_kitMint
  simp [Nat.not_le_of_lt hUnder]

theorem enclavex_kit_zero_owner_rejected (st : ContractState) :
    enclavex_kitAcceptOwner st 0 = none := by
  simp [enclavex_kitAcceptOwner]
end LeanVerify
