import CannasHarness.Chapter11HoferNativeCRCommonCutoffBudget

/-! The true seam-tangential shifts keep the coefficient branch.
Common source and Hessian budgets give a single difference cutoff
bound, independent of the test step and of the actual row. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24200000
set_option synthInstance.maxHeartbeats 1350000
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

def nativeHoferCRSharedBranchDifferenceCap (ε : ℝ) (M N L : NNReal) (E : ℝ) : ℝ :=
  3*(((L:ℝ)*(N:ℝ)^2)^2*(2*(ε/4))^2+((M:ℝ)*(N:ℝ))^2*(E+E))

def nativeHoferCRSharedShiftedSourceCap (ε : ℝ) (K M N L : NNReal) (E : ℝ) : ℝ :=
  2*nativeHoferCRSharedBranchDifferenceCap ε M N L E+2*(K:ℝ)^2*E

def nativeHoferCRSharedMixedDifferenceCap (ε : ℝ) (K M N L m s t a : NNReal) (E : ℝ) : ℝ :=
  nativeHoferCRSharedCutoffBudget m s t a (nativeHoferCRSharedShiftedSourceCap ε K M N L E) E

theorem native_hofer_CR_shared_mixed_difference_cap_nonnegative
    (ε : ℝ) (K M N L m s t a : NNReal) (E : ℝ) (hE : 0≤E) :
    0≤nativeHoferCRSharedMixedDifferenceCap ε K M N L m s t a E := by
  unfold nativeHoferCRSharedMixedDifferenceCap nativeHoferCRSharedCutoffBudget
    nativeHoferCRSharedShiftedSourceCap nativeHoferCRSharedBranchDifferenceCap
  positivity

theorem native_hofer_CR_shared_energy_bound_each
    (p : P) (r : ℝ) (H : Fin 2→P→W) (E : ℝ)
    (hE : nativeHoferCRSharedEnergy p r (H 0)+nativeHoferCRSharedEnergy p r (H 1)≤E)
    (j : Fin 2) : nativeHoferCRSharedEnergy p r (H j)≤E := by
  fin_cases j
  · exact (le_add_of_nonneg_right (native_hofer_CR_shared_energy_nonnegative p r (H 1))).trans hE
  · exact (le_add_of_nonneg_left (native_hofer_CR_shared_energy_nonnegative p r (H 0))).trans hE

theorem native_hofer_CR_shared_tangential_differences_energy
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
    (E : ℝ) (hE : ∀ i,nativeHoferCRSharedEnergy p ε (H i 0)+nativeHoferCRSharedEnergy p ε (H i 1)≤E)
    (h : ℝ) (hh : h≠0) (hsmall : |h|<ε/4) (i : Fin 2) :
    let dH := fun j=>nativeHoferCRVectorDifference (H i j) domainT h
    (∀ j,MemLp (dH j) 2 (Measure.restrict ν (ball p r))) ∧
      nativeHoferCRSharedEnergy p r (dH 0)+nativeHoferCRSharedEnergy p r (dH 1)≤
        nativeHoferCRSharedMixedDifferenceCap ε K M N L m s t a E := by
  let qh := nativeHoferCRVectorDifference (q i) domainT h
  let dH := fun j=>nativeHoferCRVectorDifference (H i j) domainT h
  let dF := nativeHoferCRWeakDifferenceSource A (F i) (H i 0) domainT h
  let δ := ε/4
  have hNorm : ‖h • domainT‖=|h| := by
    rw [norm_smul,native_hofer_CR_domain_basis_norm_one.2,mul_one,Real.norm_eq_abs]
  have hbuf : δ+‖h • domainT‖<ε := by rw [hNorm]; dsimp [δ]; linarith
  have hSmall : δ+‖h • domainT‖<ε/2 := by rw [hNorm]; dsimp [δ]; linarith
  have hj (k : Fin 2) :
      MemLp (nativeHoferCRVectorDifference (q k) domainT h) 2 (Measure.restrict ν (ball p δ)) ∧
        nativeHoferCRSharedEnergy p δ (nativeHoferCRVectorDifference (q k) domainT h)≤E := by
    have h := native_hofer_CR_weak_directional_segment_Jensen p ε δ (ε/2) domainT h hh hSmall
      (half_lt_self hε) (q k) (H k 1) (hW k).value_mem ((hW k).hessian_mem 1) ((hW k).weak_tests 1)
    have h₁ := native_hofer_CR_shared_energy_le_of_radius_le p (half_lt_self hε).le (H k 1)
      ((hW k).hessian_mem 1)
    exact ⟨h.1,h.2.trans (h₁.trans (native_hofer_CR_shared_energy_bound_each p ε (H k) E (hE k) 1))⟩
  have hQ : nativeHoferCRSharedEnergy p δ qh≤E := (hj i).2
  have hZ := native_hofer_CR_actual_tangential_force_square_estimate B (q i) (q 0) (F i) p δ ε M N L
    (hF i) (fun _ hz=>⟨(hB _ hz).1,(hB _ hz).2 i,(hB _ hz).2 0⟩) hLip h hh hbuf
    (hW i).force_mem (hj i).1 (hj 0).1
  have hForce : nativeHoferCRSharedEnergy p δ (nativeHoferCRVectorDifference (F i) domainT h)≤
      nativeHoferCRSharedBranchDifferenceCap ε M N L E := by
    unfold nativeHoferCRSharedBranchDifferenceCap
    rw [native_hofer_CR_shared_ball_volume_square p δ (by dsimp [δ]; positivity)] at hZ
    exact hZ.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (hj i).2 (hj 0).2) (sq_nonneg _)))
      (by norm_num))
  have hDat := native_hofer_CR_weak_actual_difference_equation p ε δ A hA (q i) (H i 0) (H i 1)
    (F i) domainT h hh hbuf (hW i).value_mem ((hW i).hessian_mem 0) ((hW i).hessian_mem 1)
    (hW i).force_mem ((hW i).weak_tests 0) ((hW i).weak_tests 1) (hW i).residual
  have hFull : nativeHoferCRSharedEnergy p δ dF≤nativeHoferCRSharedShiftedSourceCap ε K M N L E := by
    have hs := hDat.source_square
    rw [native_hofer_CR_domain_basis_norm_one.2,mul_one] at hs
    exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left hForce (by norm_num))
      (mul_le_mul_of_nonneg_left (native_hofer_CR_shared_energy_bound_each p ε (H i) E (hE i) 0) (by positivity)))
  have hDW : NativeHoferCRSharedWeakRow p δ A qh dH dF := by
    refine ⟨hDat.quotient_mem,?_,hDat.source_mem,?_,hDat.equation_ae⟩
    · intro j
      fin_cases j
      · exact hDat.s_mem
      · exact hDat.t_mem
    · intro j φ hc hs
      fin_cases j
      · exact (hDat.tests φ hc hs).1
      · exact (hDat.tests φ hc hs).2
  have hbd : closedBall p b⊆ball p ε := closedBall_subset_ball (by linarith)
  have hPlate := native_hofer_CR_fixed_window_cutoff_row_energy p δ r b hb A qh dH dF hDW
    (hA.continuousOn.mono hbd) (fun z hz=>hNear z (hbd hz)) χ m s t a hχ (fun z hz=>hBd z (hbd hz))
  refine ⟨fun j=>(hDW.nested (hχ.buffered.le.trans hb.le)).hessian_mem j,hPlate.trans ?_⟩
  exact native_hofer_CR_shared_cutoff_budget_mono m s t a
    ((native_hofer_CR_shared_energy_le_of_radius_le p hb.le dF hDW.force_mem).trans hFull)
    ((native_hofer_CR_shared_energy_le_of_radius_le p hb.le qh hDW.value_mem).trans hQ)

#print axioms native_hofer_CR_shared_mixed_difference_cap_nonnegative
#print axioms native_hofer_CR_shared_tangential_differences_energy
end CannasHarness.Smooth.Ch11HoferNativeBoundary
