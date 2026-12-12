import CannasHarness.Chapter27ActualNormalTaylorCoefficient
import CannasHarness.Chapter27ActualLocalSmoothCongruence
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27NonlinearNormal
open Ch27Congruence
local instance nonlinearOperatorGroup {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] :
    NormedAddCommGroup (N →L[ℝ] N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance nonlinearOperatorSpace {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] :
    NormedSpace ℝ (N →L[ℝ] N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- ACTUAL derivative of (x,y)↦(x,T(x,y)y), derived from true smoothness
and T(0)=identity, not a supplied derivative/inverse witness. -/
theorem actual_nonlinear_map_hasFDerivAt_identity (T : F × N → N →L[ℝ] N)
    (hT : ContDiffAt ℝ ∞ T 0) (h0 : T 0 = ContinuousLinearMap.id ℝ N) :
    HasFDerivAt (fun q : F × N => (q.1,T q q.2))
      (ContinuousLinearMap.id ℝ (F × N)) 0 := by
  have hD : HasFDerivAt T (fderiv ℝ T 0) 0 := (hT.differentiableAt (by simp)).hasFDerivAt
  let ev : (N →L[ℝ] N) →L[ℝ] N →L[ℝ] N := ContinuousLinearMap.id ℝ (N →L[ℝ] N)
  have hd := ev.hasFDerivAt_of_bilinear hD
    ((ContinuousLinearMap.snd ℝ F N).hasFDerivAt (x := 0))
  have heq : ev.precompR (F × N) (T 0) (ContinuousLinearMap.snd ℝ F N) +
      ev.precompL (F × N) (fderiv ℝ T 0) ((ContinuousLinearMap.snd ℝ F N) (0 : F × N)) =
      ContinuousLinearMap.snd ℝ F N := by
    apply ContinuousLinearMap.ext
    intro q
    change T 0 q.2 + fderiv ℝ T 0 q (0 : N) = q.2
    rw [h0]
    simp
  rw [heq] at hd
  have hp := ((ContinuousLinearMap.fst ℝ F N).hasFDerivAt (x := (0 : F × N))).prodMk hd
  convert! hp using 1

section Finite
variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ N]

/-- Constructs a genuine nonlinear C-infinity local chart from the ACTUAL
smooth coefficient and true nondegenerate base. Both inverse directions,
actual identity derivative and exact map(x,y)=(x,S(A(x,y))y) are proved by
the SECOND IFT. No selector, coordinate chart or derivative is assumed. -/
theorem exists_actual_nonlinear_congruence_chart
    (O : Set (F × N)) (hO : IsOpen O) (hO0 : (0 : F × N) ∈ O)
    (A : F × N → symmetricBilinears (E := N)) (hA : ContDiffOn ℝ ∞ A O)
    (hND : ∀ u : N, (∀ v : N, (A 0 : N →L[ℝ] N →L[ℝ] ℝ) u v = 0) → u = 0) :
    ∃ S : symmetricBilinears (E := N) → N →L[ℝ] N,
      S (A 0) = ContinuousLinearMap.id ℝ N ∧
      ∃ e : OpenPartialHomeomorph (F × N) (F × N),
        0 ∈ e.source ∧ e 0 = 0 ∧ e.source ⊆ O ∧
        ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
        ContDiffOn ℝ ∞ (fun q => S (A q)) e.source ∧
        EqOn e (fun q => (q.1,S (A q) q.2)) e.source ∧
        HasFDerivAt (e : F × N → F × N) (ContinuousLinearMap.id ℝ (F × N)) 0 ∧
        (∀ q ∈ e.source, (e q).1 = q.1) ∧
        (∀ q ∈ e.source, (e q).2 = 0 ↔ q.2 = 0) ∧
        ∀ q ∈ e.source, (A 0 : N →L[ℝ] N →L[ℝ] ℝ) (e q).2 (e q).2 =
          (A q : N →L[ℝ] N →L[ℝ] ℝ) q.2 q.2 := by
  obtain ⟨C,hC,hC0,S,hS,hS0,hSInv,hSval⟩ := exists_actual_local_smooth_congruence (A 0) hND
  let V := O ∩ A ⁻¹' C
  have hV : IsOpen V := hA.continuousOn.isOpen_inter_preimage hO hC
  have hV0 : (0 : F × N) ∈ V := ⟨hO0,hC0⟩
  have hSA : ContDiffOn ℝ ∞ (fun q => S (A q)) V :=
    hS.comp (hA.mono (fun _ h => h.1)) (fun _ h => h.2)
  let T : F × N → F × N := fun q => (q.1,S (A q) q.2)
  have hT : ContDiffOn ℝ ∞ T V := contDiffOn_fst.prodMk (hSA.clm_apply contDiffOn_snd)
  have hTat : ContDiffAt ℝ ∞ T 0 := (hT 0 hV0).contDiffAt (hV.mem_nhds hV0)
  have hD : HasFDerivAt T (ContinuousLinearMap.id ℝ (F × N)) 0 :=
    actual_nonlinear_map_hasFDerivAt_identity (fun q => S (A q))
      ((hSA 0 hV0).contDiffAt (hV.mem_nhds hV0)) hS0
  have hDZ : HasFDerivAt T (ContinuousLinearEquiv.refl ℝ (F × N)).toContinuousLinearMap 0 := hD
  let a := hTat.toOpenPartialHomeomorph T hDZ (by simp)
  have ha0 : (0 : F × N) ∈ a.source := hTat.mem_toOpenPartialHomeomorph_source hDZ (by simp)
  let b := a.restrOpen V hV
  have hb0 : (0 : F × N) ∈ b.source := ⟨ha0,hV0⟩
  have hb : ContMDiffOn 𝓘(ℝ,F × N) 𝓘(ℝ,F × N) ∞ b b.source :=
    (hT.mono (fun _ h => h.2)).contMDiffOn
  have hI : (ContinuousLinearEquiv.refl ℝ (F × N)).toContinuousLinearMap =
      mfderiv 𝓘(ℝ,F × N) 𝓘(ℝ,F × N) b 0 := by
    rw [mfderiv_eq_fderiv]
    exact hD.fderiv.symm
  obtain ⟨e,he0,hes,heq,he,hi⟩ := Ch23ProperSlice.exists_smooth_inverse_shrink b 0 hb0 hb
    (ContinuousLinearEquiv.refl ℝ (F × N)) hI
  have hsV {q : F × N} (hq : q ∈ e.source) : q ∈ V := (hes hq).2
  have heT : EqOn e T e.source := heq
  have hT0 : T 0 = 0 := by
    change ((0 : F),S (A 0) (0 : N)) = (0,0)
    rw [map_zero]
  have heZ : e 0 = 0 := (heT he0).trans hT0
  have hEv : (e : F × N → F × N) =ᶠ[𝓝 0] T := by
    filter_upwards [e.open_source.mem_nhds he0] with q hq
    exact heT hq
  have hDe : HasFDerivAt (e : F × N → F × N) (ContinuousLinearMap.id ℝ (F × N)) 0 :=
    hD.congr_of_eventuallyEq hEv
  have hFirst {q : F × N} (hq : q ∈ e.source) : (e q).1 = q.1 := by
    simpa only [T] using congrArg (fun z : F × N => z.1) (heT hq)
  refine ⟨S,hS0,e,he0,heZ,(fun _ h => (hsV h).1),he.contDiffOn,hi.contDiffOn,
    hSA.mono (fun _ h => hsV h),heT,hDe,(fun _ h => hFirst h),?_,?_⟩
  · intro q hq
    obtain ⟨L,hL⟩ := hSInv (A q) (hsV hq).2
    have hec : (e q).2 = S (A q) q.2 := by
      simpa only [T] using congrArg (fun z : F × N => z.2) (heT hq)
    rw [hec,← hL]
    change L q.2 = 0 ↔ q.2 = 0
    constructor
    · intro h
      apply L.injective
      exact h.trans L.map_zero.symm
    · intro h
      rw [h,map_zero]
  · intro q hq
    have hec : (e q).2 = S (A q) q.2 := by
      simpa only [T] using congrArg (fun z : F × N => z.2) (heT hq)
    rw [hec]
    exact hSval (A q) (hsV hq).2 q.2 q.2

#print axioms exists_actual_nonlinear_congruence_chart
end Finite
#print axioms actual_nonlinear_map_hasFDerivAt_identity
end CannasHarness.Smooth.Ch27NonlinearNormal
