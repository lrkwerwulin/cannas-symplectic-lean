import CannasHarness.Chapter30ActualFaithfulLinearQuotient
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! For a faithful finite linear action, each nonidentity fixed
set is a proper *actual linear subspace*. Its additive Haar
measure is zero. The regular set is invariant, open, dense
and full measure, including relative to every genuine open
subdomain of the vector model. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
namespace CannasHarness.Smooth.Ch30ActualEffectiveLinearModel

variable {H E : Type*} [Group H] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (ρ : H→*(E≃L[ℝ]E))

def actualLinearRepFixedSubspace (a : H) : Submodule ℝ E :=
  ((ρ a).toContinuousLinearMap-ContinuousLinearMap.id ℝ E).toLinearMap.ker

theorem mem_actualLinearRepFixedSubspace (a : H) (x : E) :
    x∈actualLinearRepFixedSubspace ρ a ↔ (ρ a) x=x := by
  change ((ρ a) x-x=0) ↔ (ρ a) x=x
  exact sub_eq_zero

theorem actual_linear_rep_fixed_isClosed (a : H) :
    IsClosed (actualLinearRepFixedSubspace ρ a:Set E) := by
  have h : (actualLinearRepFixedSubspace ρ a:Set E)={x | (ρ a) x=x} :=
    Set.ext fun x=>mem_actualLinearRepFixedSubspace ρ a x
  rw [h]
  exact isClosed_eq (ρ a).continuous continuous_id

theorem actual_linear_rep_fixed_ne_top (hρ : Injective ρ) (a : H) (ha : a≠1) :
    actualLinearRepFixedSubspace ρ a≠⊤ := by
  intro h
  apply ha
  apply hρ
  apply ContinuousLinearEquiv.ext
  funext x
  have hx : x∈actualLinearRepFixedSubspace ρ a := by rw [h]; exact Submodule.mem_top
  have h₁ := (mem_actualLinearRepFixedSubspace ρ a x).mp hx
  rw [map_one]
  exact h₁

def actualLinearRepRegular : Set E :=
  {x | ∀ a : H,(ρ a) x=x → a=1}

theorem actual_linear_rep_regular_compl :
    (actualLinearRepRegular ρ)ᶜ=⋃ a : {a : H // a≠1},(actualLinearRepFixedSubspace ρ a.val:Set E) := by
  classical
  ext x
  constructor
  · intro hx
    change ¬ (∀ a : H,(ρ a) x=x → a=1) at hx
    push Not at hx
    obtain ⟨a,hFix,ha⟩ := hx
    exact Set.mem_iUnion.mpr ⟨⟨a,ha⟩,(mem_actualLinearRepFixedSubspace ρ a x).mpr hFix⟩
  · intro hx h
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
    exact a.property (h a.val ((mem_actualLinearRepFixedSubspace ρ a.val x).mp ha))

theorem actual_linear_rep_regular_invariant (k : H) (x : E) :
    (ρ k) x∈actualLinearRepRegular ρ ↔ x∈actualLinearRepRegular ρ := by
  have hGo (b : H) (v : E) (hv : v∈actualLinearRepRegular ρ) :
      (ρ b) v∈actualLinearRepRegular ρ := by
    intro a ha
    have hf : (ρ (b⁻¹*a*b)) v=v := calc
      _=(ρ b⁻¹) ((ρ a) ((ρ b) v)) := by rw [map_mul,map_mul]; rfl
      _=(ρ b⁻¹) ((ρ b) v) := congrArg (ρ b⁻¹) ha
      _=(ρ (b⁻¹*b)) v := by rw [map_mul]; rfl
      _=v := by rw [inv_mul_cancel,map_one]; rfl
    have h := hv (b⁻¹*a*b) hf
    calc
      a=b*(b⁻¹*a) := (mul_inv_cancel_left b a).symm
      _=b*(b⁻¹*a*b)*b⁻¹ := by rw [←mul_assoc b (b⁻¹*a) b,mul_inv_cancel_right]
      _=1 := by rw [h,mul_one,mul_inv_cancel]
  refine ⟨fun h=>?_,hGo k x⟩
  have hh := hGo k⁻¹ ((ρ k) x) h
  have he : (ρ k⁻¹) ((ρ k) x)=x := by
    rw [←show (ρ (k⁻¹*k)) x=(ρ k⁻¹) ((ρ k) x) by rw [map_mul]; rfl,inv_mul_cancel,map_one]
    rfl
  exact he ▸ hh

theorem actual_linear_rep_regular_open [Finite H] :
    IsOpen (actualLinearRepRegular ρ) := by
  apply isClosed_compl_iff.mp
  rw [actual_linear_rep_regular_compl]
  exact isClosed_iUnion_of_finite fun a=>actual_linear_rep_fixed_isClosed ρ a.val

section Haar
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem actual_linear_rep_fixed_haar_null (hρ : Injective ρ) (a : H) (ha : a≠1) :
    μ (actualLinearRepFixedSubspace ρ a:Set E)=0 :=
  Measure.addHaar_submodule μ _ (actual_linear_rep_fixed_ne_top ρ hρ a ha)

theorem actual_linear_rep_regular_conull_dense [Finite H] (hρ : Injective ρ) :
    μ (actualLinearRepRegular ρ)ᶜ=0 ∧ Dense (actualLinearRepRegular ρ) := by
  have h : μ (actualLinearRepRegular ρ)ᶜ=0 := by
    rw [actual_linear_rep_regular_compl]
    exact measure_iUnion_null fun a=>actual_linear_rep_fixed_haar_null ρ μ hρ a.val a.property
  refine ⟨h,dense_iff_inter_open.mpr fun U hU hN=>?_⟩
  by_contra hn
  have hSub : U⊆(actualLinearRepRegular ρ)ᶜ := fun x hx hxR=>hn ⟨x,hx,hxR⟩
  exact hU.measure_ne_zero μ hN (measure_mono_null hSub h)

theorem actual_linear_rep_regular_on_open [Finite H] (hρ : Injective ρ) (V : Opens E) :
    IsOpen ((Subtype.val : V→E)⁻¹'actualLinearRepRegular ρ) ∧
    Dense ((Subtype.val : V→E)⁻¹'actualLinearRepRegular ρ) ∧
    μ ((V:Set E)\actualLinearRepRegular ρ)=0 := by
  obtain ⟨hn,hd⟩ := actual_linear_rep_regular_conull_dense ρ μ hρ
  exact ⟨(actual_linear_rep_regular_open ρ).preimage continuous_subtype_val,
    hd.preimage V.isOpen.isOpenMap_subtype_val,measure_mono_null (fun _ h=>h.2) hn⟩
end Haar

#print axioms actual_linear_rep_fixed_haar_null
#print axioms actual_linear_rep_regular_invariant
#print axioms actual_linear_rep_regular_conull_dense
#print axioms actual_linear_rep_regular_on_open
end CannasHarness.Smooth.Ch30ActualEffectiveLinearModel
