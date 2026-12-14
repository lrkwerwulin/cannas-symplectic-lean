import CannasHarness.Chapter19ActualPotentialJetTopology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-! Actual bad critical points form a closed relation. A compact set of
positions can be eliminated by proper projection. Exhaustion by countably
many such position sets gives the actual weak compact-open C² G-delta. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000
noncomputable section

open Set Function
open scoped ContDiff Topology

namespace CannasHarness.Smooth.Ch19PotentialJets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem continuous_firstAt [LocallyCompactSpace E] {U : Set E} (hU : IsOpen U) :
    Continuous (fun q : Potential hU × U => firstAt q.1 q.2) := by
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  have hp : Continuous (fun p : Potential hU => p.1) := continuous_subtype_val
  exact (hp.snd.fst.comp continuous_fst).eval continuous_snd

theorem continuous_hessianAt [LocallyCompactSpace E] {U : Set E} (hU : IsOpen U) :
    Continuous (fun q : Potential hU × U => hessianAt q.1 q.2) := by
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  have hp : Continuous (fun p : Potential hU => p.1) := continuous_subtype_val
  exact (hp.snd.snd.comp continuous_fst).eval continuous_snd

variable [FiniteDimensional ℝ E]

private def finiteModelToCovector (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] Covector E := by
  let L : Module.Dual ℝ E ≃ₗ[ℝ] Covector E := LinearMap.toContinuousLinearMap
  exact ContinuousLinearEquiv.ofFinrankEq
    ((Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm.trans L.finrank_eq)

private def hessianDet (J : E ≃L[ℝ] Covector E) (H : Hessian E) : ℝ :=
  (J.symm.toContinuousLinearMap.comp H).det

omit [FiniteDimensional ℝ E] in
private theorem continuous_hessianDet (J : E ≃L[ℝ] Covector E) :
    Continuous (hessianDet J) := by
  have hc : Continuous (fun H : Hessian E => J.symm.toContinuousLinearMap.comp H) :=
    continuous_id.const_clm_comp _
  exact ContinuousLinearMap.continuous_det.comp hc

private theorem hessianDet_nonzero_iff (J : E ≃L[ℝ] Covector E) (H : Hessian E) :
    hessianDet J H ≠ 0 ↔ Bijective H := by
  let T := J.symm.toContinuousLinearMap.comp H
  constructor
  · intro ht
    have hT : Bijective T := (T.toContinuousLinearEquivOfDetNeZero ht).bijective
    refine ⟨fun a b hx => hT.1 (congrArg J.symm hx), ?_⟩
    intro y
    obtain ⟨x,hx⟩ := hT.2 (J.symm y)
    exact ⟨x,J.symm.injective hx⟩
  · intro h ht
    have hT : Injective T := J.symm.injective.comp h.1
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp ht) (LinearMap.ker_eq_bot.mpr hT)

/-- No actual degenerate critical point in the given compact window. -/
def morseOnWindow {U : Set E} (hU : IsOpen U) (K : Set U) : Set (Potential hU) :=
  {p | ∀ x ∈ K, firstAt p x = 0 → Bijective (hessianAt p x)}

theorem morseOnWindow_isOpen {U : Set E} (hU : IsOpen U)
    (K : Set U) (hK : IsCompact K) : IsOpen (morseOnWindow hU K) := by
  let J : E ≃L[ℝ] Covector E := finiteModelToCovector E
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let q : Potential hU × K → Potential hU × U := fun z => (z.1,z.2.1)
  have hq : Continuous q := continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd)
  let B : Set (Potential hU × K) :=
    {z | firstAt z.1 z.2.1 = 0 ∧ hessianDet J (hessianAt z.1 z.2.1) = 0}
  have hc : IsClosed B := (isClosed_eq
    ((continuous_firstAt hU).comp hq) continuous_const).inter
    (isClosed_eq (((continuous_hessianDet J).comp (continuous_hessianAt hU)).comp hq)
      continuous_const)
  have he : morseOnWindow hU K = (Prod.fst '' B)ᶜ := by
    ext p
    change (∀ x ∈ K, firstAt p x = 0 → Bijective (hessianAt p x)) ↔
      ¬ p ∈ Prod.fst '' B
    constructor
    · intro hp hpB
      rcases hpB with ⟨⟨f,x⟩,hx,heq⟩
      change f = p at heq
      subst f
      exact ((hessianDet_nonzero_iff J _).mpr (hp x.1 x.2 hx.1)) hx.2
    · intro hp x hx hy
      apply (hessianDet_nonzero_iff J _).mp
      intro hd
      exact hp ⟨(p,⟨x,hx⟩),⟨hy,hd⟩,rfl⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace B hc).isOpen_compl

theorem actual_morse_isGdelta {U : Set E} (hU : IsOpen U) :
    IsGδ {p : Potential hU | Morse p} := by
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  have he : {p : Potential hU | Morse p} =
      ⋂ n : ℕ, morseOnWindow hU (compactCovering U n) := by
    ext p
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro hp n x _ hx
      exact hp x hx
    · intro hp x hx
      obtain ⟨n,hn⟩ := exists_mem_compactCovering x
      exact hp n x hn hx
  rw [he]
  exact IsGδ.iInter_of_isOpen (fun n =>
    morseOnWindow_isOpen hU _ (isCompact_compactCovering U n))

#print axioms hessianDet_nonzero_iff
#print axioms morseOnWindow_isOpen
#print axioms actual_morse_isGdelta

end CannasHarness.Smooth.Ch19PotentialJets
