import CannasHarness.Chapter30ActualKernelCrossBaseCharts
import CannasHarness.Chapter30ActualKernelTripleBaseChartDomains

/-!
# Three different coordinates for the same intrinsic kernel vector

The cocycle is proved by faithful decoding on the genuine third unit
window. It reuses the native two-chart decode identities, not the
same-base operator cocycle.
-/

namespace Cannas.ActualMovingKernel

open Set
open scoped ContDiff Ring

section InjectiveDecode

variable {B X E : Type*} {V : B → Type*}
  [TopologicalSpace B] [NormedAddCommGroup X]
  [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (c : OpenPartialHomeomorph B X) (f : ∀ p, V p ≃L[ℝ] E)
  (Q : ∀ p, V p →L[ℝ] V p) (a : X)

local notation "P" => (actualProjectionInBaseChart c f Q)
local notation "S" => (kernelTransport P a)
local notation "W" => (crossBaseKernelWindow c f Q a)

theorem actualKernelBaseChartDecode_injOn :
    InjOn (actualKernelBaseChartDecode c f Q a) (Prod.fst ⁻¹' W) := by
  rintro ⟨x,v⟩ hx ⟨y,u⟩ hy he
  have hx' : x ∈ W := hx
  have hy' : y ∈ W := hy
  have hxy : x = y := c.symm.injOn hx'.1 hy'.1 (congrArg Sigma.fst he)
  subst y
  have he' : (f (c.symm x)).symm (S x v) = (f (c.symm x)).symm (S x u) :=
    sigma_mk_injective he
  have hS : S x v = S x u := (f (c.symm x)).symm.injective he'
  refine Prod.ext rfl (Subtype.ext ?_)
  exact (operator_inverse_apply_apply (S x) hx'.2 v).symm.trans
    ((congrArg (fun q => (S x)⁻¹ʳ q) hS).trans (operator_inverse_apply_apply (S x) hx'.2 u))

end InjectiveDecode

section ThreeCharts

variable {B X E₀ E₁ E₂ : Type*} {V : B → Type*}
  [TopologicalSpace B] [NormedAddCommGroup X]
  [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  (c₀ c₁ c₂ : OpenPartialHomeomorph B X)
  (f₀ : ∀ p, V p ≃L[ℝ] E₀) (f₁ : ∀ p, V p ≃L[ℝ] E₁) (f₂ : ∀ p, V p ≃L[ℝ] E₂)
  (Q : ∀ p, V p →L[ℝ] V p) (a₀ a₁ a₂ : X)

local notation "K₀" => (LinearMap.ker (ContinuousLinearMap.toLinearMap
  (actualProjectionInBaseChart c₀ f₀ Q a₀)))
local notation "D₁₂" => (crossBaseKernelDomain c₁ c₂ f₁ f₂ Q a₁ a₂)
local notation "T₀" => (crossBaseTripleKernelDomain c₀ c₁ c₂ f₀ f₁ f₂ Q a₀ a₁ a₂)
local notation "W₂" => (crossBaseKernelWindow c₂ f₂ Q a₂)

theorem crossBaseKernelProduct_cocycle (ha₀ : a₀ ∈ c₀.target) (ha₁ : a₁ ∈ c₁.target)
    (ha₂ : a₂ ∈ c₂.target)
    (idem : ∀ p ∈ (c₀.source ∪ c₁.source) ∪ c₂.source, Q p * Q p = Q p)
    (w : X × K₀) (hw : w.1 ∈ T₀) :
    let h₁ := idem _ (Or.inl (Or.inr (c₁.map_target ha₁)))
    let h₂ := idem _ (Or.inr (c₂.map_target ha₂))
    crossBaseKernelProduct c₁ c₂ f₁ f₂ Q a₁ a₂ h₂
      (crossBaseKernelProduct c₀ c₁ f₀ f₁ Q a₀ a₁ h₁ w) =
    crossBaseKernelProduct c₀ c₂ f₀ f₂ Q a₀ a₂ h₂ w := by
  dsimp only
  let h₁ := idem _ (Or.inl (Or.inr (c₁.map_target ha₁)))
  let h₂ := idem _ (Or.inr (c₂.map_target ha₂))
  let z := crossBaseKernelProduct c₀ c₁ f₀ f₁ Q a₀ a₁ h₁ w
  let via := crossBaseKernelProduct c₁ c₂ f₁ f₂ Q a₁ a₂ h₂ z
  let direct := crossBaseKernelProduct c₀ c₂ f₀ f₂ Q a₀ a₂ h₂ w
  change via = direct
  have hz : z.1 ∈ D₁₂ := hw.2
  have hw' := crossBaseTripleKernelDomain_direct c₀ c₁ c₂ f₀ f₁ f₂ Q a₀ a₁ a₂ hw
  have hv : via.1 ∈ W₂ := (crossBaseKernelDomain_mapsTo c₁ c₂ f₁ f₂ Q a₁ a₂ hz).1.2
  have hd : direct.1 ∈ W₂ := (crossBaseKernelDomain_mapsTo c₀ c₂ f₀ f₂ Q a₀ a₂ hw').1.2
  have idem₀₁ : ∀ p ∈ c₀.source ∪ c₁.source, Q p * Q p = Q p := fun p hp => idem p (Or.inl hp)
  have idem₁₂ : ∀ p ∈ c₁.source ∪ c₂.source, Q p * Q p = Q p := by
    intro p hp
    rcases hp with hp | hp
    · exact idem p (Or.inl (Or.inr hp))
    · exact idem p (Or.inr hp)
  have idem₀₂ : ∀ p ∈ c₀.source ∪ c₂.source, Q p * Q p = Q p := by
    intro p hp
    rcases hp with hp | hp
    · exact idem p (Or.inl (Or.inl hp))
    · exact idem p (Or.inr hp)
  have e₀₁ := crossBaseKernelProduct_decodes_same c₀ c₁ f₀ f₁ Q a₀ a₁ ha₀ ha₁ idem₀₁ w hw.1
  have e₁₂ := crossBaseKernelProduct_decodes_same c₁ c₂ f₁ f₂ Q a₁ a₂ ha₁ ha₂ idem₁₂ z hz
  have e₀₂ := crossBaseKernelProduct_decodes_same c₀ c₂ f₀ f₂ Q a₀ a₂ ha₀ ha₂ idem₀₂ w hw'
  exact actualKernelBaseChartDecode_injOn c₂ f₂ Q a₂ (x₁ := via) (x₂ := direct) hv hd
    (e₁₂.trans (e₀₁.trans e₀₂.symm))

end ThreeCharts

end Cannas.ActualMovingKernel
