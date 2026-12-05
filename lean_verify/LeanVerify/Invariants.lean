import LeanVerify.Transitions
namespace LeanVerify
def enclavex_kitSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= enclavex_kitMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
