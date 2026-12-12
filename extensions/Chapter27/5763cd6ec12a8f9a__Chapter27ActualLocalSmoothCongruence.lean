import CannasHarness.Chapter27ActualSymmetricCongruencePolynomial
import CannasHarness.CodexAIGCChapter23SliceSmoothInverse
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27Congruence
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local instance bilinearNormedGroupIFT : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance bilinearNormedSpaceIFT : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- Actual inverse-function construction on the TRUE symmetric-bilinear
space, with genuinely C-infinity forward AND inverse on OPEN domains.
No congruence, inverse, square root or IFT witness is a premise. -/
theorem exists_actual_congruence_inverse (B : symmetricBilinears (E := E))
    (hND : ∀ u : E, (∀ v : E, (B : E →L[ℝ] E →L[ℝ] ℝ) u v = 0) → u = 0) :
    ∃ e : OpenPartialHomeomorph (symmetricBilinears (E := E)) (symmetricBilinears (E := E)),
      0 ∈ e.source ∧ e 0 = B ∧
      EqOn e (congruencePolynomial B hND) e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      B ∈ e.target ∧ e.symm B = 0 := by
  let f := congruencePolynomial B hND
  have hf : ContDiff ℝ ∞ f := congruencePolynomial_contDiff B hND
  have hD : HasFDerivAt f
      (ContinuousLinearEquiv.refl ℝ (symmetricBilinears (E := E))).toContinuousLinearMap 0 :=
    congruencePolynomial_hasFDerivAt_zero B hND
  let a := hf.contDiffAt.toOpenPartialHomeomorph f hD (by simp)
  have hp : (0 : symmetricBilinears (E := E)) ∈ a.source :=
    hf.contDiffAt.mem_toOpenPartialHomeomorph_source hD (by simp)
  have ha : ContMDiffOn 𝓘(ℝ,symmetricBilinears (E := E))
      𝓘(ℝ,symmetricBilinears (E := E)) ∞ a a.source :=
    hf.contMDiff.contMDiffOn
  have hA : (ContinuousLinearEquiv.refl ℝ (symmetricBilinears (E := E))).toContinuousLinearMap =
      mfderiv 𝓘(ℝ,symmetricBilinears (E := E)) 𝓘(ℝ,symmetricBilinears (E := E)) a 0 := by
    rw [mfderiv_eq_fderiv]
    exact hD.fderiv.symm
  obtain ⟨e,he0,_hes,heq,he,hi⟩ :=
    Ch23ProperSlice.exists_smooth_inverse_shrink a 0 hp ha
      (ContinuousLinearEquiv.refl ℝ (symmetricBilinears (E := E))) hA
  have hval : e 0 = B := (heq he0).trans (congruencePolynomial_zero B hND)
  have htar : B ∈ e.target := hval ▸ e.map_source he0
  have hinv : e.symm B = 0 := (congrArg e.symm hval).symm.trans (e.left_inv he0)
  exact ⟨e,he0,hval,heq,he.contDiffOn,hi.contDiffOn,htar,hinv⟩

/-- Genuine local smooth congruence for every actual nondegenerate real
symmetric form. Constructs OPEN U and C-infinity S(A) with S(B)=identity,
proves S(A) is an actual continuous linear E-equivalence on U, and proves
B(S(A)u,S(A)v)=A(u,v). Nothing is assumed about the desired selector.
This is a local linear congruence, NOT yet a Morse-Bott coordinate chart. -/
theorem exists_actual_local_smooth_congruence (B : symmetricBilinears (E := E))
    (hND : ∀ u : E, (∀ v : E, (B : E →L[ℝ] E →L[ℝ] ℝ) u v = 0) → u = 0) :
    ∃ U : Set (symmetricBilinears (E := E)), IsOpen U ∧ B ∈ U ∧
      ∃ S : symmetricBilinears (E := E) → E →L[ℝ] E,
        ContDiffOn ℝ ∞ S U ∧ S B = ContinuousLinearMap.id ℝ E ∧
        (∀ A ∈ U, ∃ T : E ≃L[ℝ] E, T.toContinuousLinearMap = S A) ∧
        ∀ A ∈ U, ∀ u v : E, (B : E →L[ℝ] E →L[ℝ] ℝ) (S A u) (S A v) =
          (A : E →L[ℝ] E →L[ℝ] ℝ) u v := by
  obtain ⟨e,he0,_heB,heq,_he,hi,hB,hinv⟩ := exists_actual_congruence_inverse B hND
  let L : symmetricBilinears (E := E) →L[ℝ] (E →L[ℝ] E) :=
    halfCongruenceGenerator (E := E) B hND
  let S : symmetricBilinears (E := E) → E →L[ℝ] E :=
    fun A => ContinuousLinearMap.id ℝ E + L (e.symm A)
  have hs : ContDiffOn ℝ ∞ S e.target :=
    contDiffOn_const.add (L.contDiff.contDiffOn.comp hi (fun _ _ => mem_univ _))
  have hsB : S B = ContinuousLinearMap.id ℝ E := by simp only [S,hinv,L.map_zero,add_zero]
  let invertibleOperators : Set (E →L[ℝ] E) := range (fun T : E ≃L[ℝ] E => T.toContinuousLinearMap)
  have hinvertibleOperators : IsOpen invertibleOperators := ContinuousLinearEquiv.isOpen
  let U := e.target ∩ S ⁻¹' invertibleOperators
  have hU : IsOpen U := hs.continuousOn.isOpen_inter_preimage e.open_target hinvertibleOperators
  have hbU : B ∈ U := ⟨hB,by change S B ∈ invertibleOperators; rw [hsB]; exact ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩⟩
  refine ⟨U,hU,hbU,S,hs.mono (fun _ h => h.1),hsB,(fun _ h => h.2),?_⟩
  intro A hA u v
  have hk : e.symm A ∈ e.source := e.map_target hA.1
  have hpoly : congruencePolynomial B hND (e.symm A) = A :=
    (heq hk).symm.trans (e.right_inv hA.1)
  have h := congruencePolynomial_identity B hND (e.symm A) u v
  rw [hpoly] at h
  exact h.symm

#print axioms exists_actual_congruence_inverse
#print axioms exists_actual_local_smooth_congruence
end CannasHarness.Smooth.Ch27Congruence
