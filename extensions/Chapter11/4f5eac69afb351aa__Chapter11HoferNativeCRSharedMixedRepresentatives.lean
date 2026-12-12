import CannasHarness.Chapter11HoferNativeCRSharedMixedDifferenceBudget

/-! On the same fixed inner window, the bound gives genuine L²
representatives of the actual tangential Hessian derivatives and
the matching mixed direction. No normal-normal pasting is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20500000
set_option synthInstance.maxHeartbeats 1200000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "D" => W→L[ℝ]O
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

structure NativeHoferCRSharedMixedRepresentatives
    (p : P) (r : ℝ) (H G : Fin 2→Fin 2→P→W) (Cap : ℝ) : Prop where
  l2 : ∀ i j,MemLp (G i j) 2 (Measure.restrict ν (ball p r))
  energy : ∀ i j,nativeHoferCRSharedEnergy p r (G i j)≤Cap
  tangent_tests : ∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p r→
    NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p r)) (H i j) (G i j) φ domainT
  mixed_tests : ∀ (i : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p r→
    NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p r)) (H i 1) (G i 0) φ domainS

theorem native_hofer_CR_shared_mixed_representatives_of_difference_cap
    (p : P) (ε r : ℝ) (hε : 0<ε) (hr : 0<r) (hrε : r<ε/4)
    (A : P→O) (q F : Fin 2→P→W) (H : Fin 2→Fin 2→P→W)
    (hW : ∀ i,NativeHoferCRSharedWeakRow p ε A (q i) (H i) (F i))
    (C : ℝ) (hC : 0≤C)
    (hD : ∀ h : ℝ,h≠0→|h|<ε/4→∀ i,
      let dH := fun j=>nativeHoferCRVectorDifference (H i j) domainT h
      (∀ j,MemLp (dH j) 2 (Measure.restrict ν (ball p r))) ∧
      nativeHoferCRSharedEnergy p r (dH 0)+nativeHoferCRSharedEnergy p r (dH 1)≤C) :
    ∃ G : Fin 2→Fin 2→P→W,NativeHoferCRSharedMixedRepresentatives p r H G (4*C) := by
  let h := nativeHoferCRPositiveStep (ε/4)
  have hh (n : ℕ) : 0<h n ∧ h n<ε/4 := native_hofer_CR_positive_step_lt (by positivity) n
  have ha (n : ℕ) : |h n|<ε/4 := by rw [abs_of_pos (hh n).1]; exact (hh n).2
  have hs (n : ℕ) : (fun z : P=>z+h n • domainT) '' ball p r⊆ball p ε := by
    apply (native_hofer_CR_fixed_inner_ball_shift_subset p (h n • domainT) ε r ?_).2
    rw [norm_smul,native_hofer_CR_domain_basis_norm_one.2,mul_one,Real.norm_eq_abs]
    linarith [ha n]
  have hR : r<ε := by linarith
  have hData (i j : Fin 2) (n : ℕ) :
      MemLp (nativeHoferCRVectorDifference (H i j) domainT (h n)) 2 (Measure.restrict ν (ball p r)) ∧
      nativeHoferCRSharedEnergy p r (nativeHoferCRVectorDifference (H i j) domainT (h n))≤C := by
    obtain ⟨hm,hq⟩ := hD (h n) ((hh n).1.ne') (ha n) i
    exact ⟨hm j,native_hofer_CR_shared_energy_bound_each p r
      (fun k=>nativeHoferCRVectorDifference (H i k) domainT (h n)) C hq j⟩
  have hRep (i j : Fin 2) : ∃ G : P→W,MemLp G 2 (Measure.restrict ν (ball p r)) ∧
      nativeHoferCRSharedEnergy p r G≤4*C ∧
      ∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆ball p r→
        NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p r)) (H i j) G φ domainT :=
    native_hofer_CR_vector_directional_weak_Riesz_from_differences p ε r hR.le (H i j) ((hW i).hessian_mem j)
      domainT h (native_hofer_CR_positive_step_tendsto_zero (ε/4)) (fun n=>(hh n).1.ne') hs C hC
      (fun n=>(hData i j n).1) (fun n=>(hData i j n).2)
  choose G hG using hRep
  refine ⟨G,(fun i j=>(hG i j).1),(fun i j=>(hG i j).2.1),
    (fun i j=>(hG i j).2.2),?_⟩
  intro i φ hc hφ
  exact native_hofer_CR_actual_mixed_normal_weak_test_C1 p ε r hr hR (q i) (H i)
    (hW i).value_mem (hW i).hessian_mem (hW i).weak_tests (G i 0) (hG i 0).2.2 φ hc hφ

theorem native_hofer_CR_shared_hessian_energy_supplies_mixed
    (p : P) (ε r b : ℝ) (hε : 0<ε) (hb : b<ε/4)
    (A : P→O) (B : P→D) (q F : Fin 2→P→W) (H : Fin 2→Fin 2→P→W)
    (K M N L : NNReal)
    (hA : LipschitzOnWith K A (ball p ε))
    (hNear : ∀ z∈ball p ε,‖A z-nativeHoferBoundaryStandardJ‖≤(1/4:ℝ))
    (hB : ∀ z∈ball p ε,‖B z‖≤(M:ℝ) ∧ ∀ i,‖q i z‖≤(N:ℝ))
    (hLip : ∀ x∈ball p ε,∀ y∈ball p ε,(x.1≤0↔y.1≤0)→‖B y-B x‖≤(L:ℝ)*‖y-x‖)
    (hF : ∀ i z,z∈ball p ε→F i z=B z (q i z) (q 0 z))
    (hW : ∀ i,NativeHoferCRSharedWeakRow p ε A (q i) (H i) (F i))
    (χ : P→ℝ) (m s t a : NNReal) (hχ : NativeHoferCRSharedCutoff p r b χ m s t)
    (hBd : ∀ z∈ball p ε,‖A z‖≤(a:ℝ))
    (E : ℝ) (hE₀ : 0≤E) (hE : ∀ i,nativeHoferCRSharedEnergy p ε (H i 0)+nativeHoferCRSharedEnergy p ε (H i 1)≤E) :
    ∃ G : Fin 2→Fin 2→P→W,NativeHoferCRSharedMixedRepresentatives p r H G
      (4*nativeHoferCRSharedMixedDifferenceCap ε K M N L m s t a E) :=
  native_hofer_CR_shared_mixed_representatives_of_difference_cap p ε r hε hχ.radius_pos
    (hχ.buffered.trans hb) A q F H hW _ (native_hofer_CR_shared_mixed_difference_cap_nonnegative ε K M N L m s t a E hE₀)
    (fun h hh hs i=>native_hofer_CR_shared_tangential_differences_energy p ε r b hε hb A B q F H K M N L
      hA hNear hB hLip hF hW χ m s t a hχ hBd E hE h hh hs i)

#print axioms native_hofer_CR_shared_mixed_representatives_of_difference_cap
#print axioms native_hofer_CR_shared_hessian_energy_supplies_mixed
end CannasHarness.Smooth.Ch11HoferNativeBoundary
