import CannasHarness.Chapter30MarkedActualClosedClockJoin
import Mathlib.GroupTheory.Perm.Sign

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000

noncomputable section
namespace Cannas.ActualCoisotropicAffine.RawSignedClockJoin
open Set Filter CannasHarness.Smooth.Ch11ActualRadialMesh
open scoped ContDiff Topology

local notation "I" => (Icc (0:ℝ) 1)

private def quadratic (t : ℝ) : ℝ := t^2
private def timeField (z : ℝ × ℝ) : ℝ := 2*z.2

private theorem quadratic_hasDerivative (t : ℝ) : HasDerivAt quadratic (2*t) t := by
  change HasDerivAt (fun s : ℝ => s^2) (2*t) t
  have h := (hasDerivAt_id t).fun_pow 2
  exact h.congr_deriv (by simp)

private theorem quadratic_solves : markedCurveSolvesOn timeField quadratic I := by
  intro t _
  exact (quadratic_hasDerivative t).hasDerivWithinAt

-- On this non-autonomous candidate, a descending AFFINE clock
-- has a negative scaled derivative, not merely a new time label.
example :
    HasDerivWithinAt (fun u => quadratic (markedClockBetween (3/4) (1/4) u))
      (-(1/2:ℝ)) I (1/2) ∧
      quadratic (markedClockBetween (3/4) (1/4) 0) = (9/16:ℝ) ∧
      quadratic (markedClockBetween (3/4) (1/4) 1) = (1/16:ℝ) := by
  have h := marked_clock_between_solves quadratic_solves (convex_Icc (0:ℝ) 1)
    (a := 3/4) (b := 1/4) (by norm_num) (by norm_num)
  have hh := h (1/2) (by norm_num)
  have hv : markedClockScaledField timeField (3/4) (1/4)
      (quadratic (markedClockBetween (3/4) (1/4) (1/2)),1/2) = -(1/2:ℝ) := by
    norm_num [markedClockScaledField,timeField,markedClockBetween,smul_eq_mul]
  rw [hv] at hh
  exact ⟨hh,by norm_num [quadratic,markedClockBetween_zero],by norm_num [quadratic,markedClockBetween_one]⟩

private def leftPoly (t : ℝ) : ℝ := if t ≤ 1/2 then quadratic t else 11
private def rightPoly (t : ℝ) : ℝ := if 1/2 ≤ t then quadratic t else -23

private theorem leftPoly_solves : markedCurveSolvesOn timeField leftPoly (Icc 0 (1/2)) := by
  intro t ht
  have h : HasDerivWithinAt quadratic (2*t) (Icc 0 (1/2)) t :=
    (quadratic_hasDerivative t).hasDerivWithinAt
  exact h.congr_of_mem (fun s hs => if_pos hs.2) ht

private theorem rightPoly_solves : markedCurveSolvesOn timeField rightPoly (Icc (1/2) 1) := by
  intro t ht
  have h : HasDerivWithinAt quadratic (2*t) (Icc (1/2) 1) t :=
    (quadratic_hasDerivative t).hasDerivWithinAt
  exact h.congr_of_mem (fun s hs => if_pos hs.1) ht

-- The ambient extensions differ on opposite sides of the seam.
-- At the seam itself the new joined derivative is the true value 1.
example :
    rightPoly (1/4) = -23 ∧ leftPoly (3/4) = 11 ∧
      HasDerivWithinAt (markedClockSplice (1/2) leftPoly rightPoly) 1 I (1/2) ∧
      markedClockSplice (1/2) leftPoly rightPoly 1 = 1 := by
  have he : leftPoly (1/2) = rightPoly (1/2) := by norm_num [leftPoly,rightPoly]
  have h := marked_actual_closed_clock_splice_solves (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) ≤ 1) leftPoly_solves rightPoly_solves he
  have hd := h (1/2) (by norm_num)
  have hv : timeField (markedClockSplice (1/2) leftPoly rightPoly (1/2),1/2) = 1 := by norm_num [timeField]
  rw [hv] at hd
  exact ⟨by norm_num [rightPoly],by norm_num [leftPoly],hd,
    by norm_num [markedClockSplice,rightPoly,quadratic]⟩

-- Previously verified flat original fixture, only for literal audits.
private abbrev P := ℝ × ℝ
private abbrev Cov := P →L[ℝ] ℝ
private abbrev Two := P [⋀^Fin 2]→L[ℝ] ℝ
private def dx : Cov := ContinuousLinearMap.fst ℝ ℝ ℝ
private def dy : Cov := ContinuousLinearMap.snd ℝ ℝ ℝ
private def area : Two := markedExteriorOne (fun q : P => q.1 • dy) 0
private def B : P → Two := fun _ => area
private def comparison : OpenPartialHomeomorph P P := OpenPartialHomeomorph.refl P
private def A : ℝ → P ≃L[ℝ] P := fun _ => ContinuousLinearEquiv.refl ℝ P
private def δ : P → Two := markedTwoDifference comparison B B
private def α : P → Cov := markedRadialPrimitive δ
private def F : P × ℝ → P := markedRelativeMoserVector B δ α

private theorem area_slots (u v : P) : area ![u,v] = u.1*v.2-v.1*u.2 := by
  have hD : HasFDerivAt (fun p : P => p.1 • dy) (dx.smulRight dy) (0:P) :=
    dx.hasFDerivAt.smul_const dy
  rw [area,markedExteriorOne_on_slots hD,markedOneDerivativePair_apply]
  rfl

private theorem area_leftND : markedTwoLeftNondegenerate area := by
  intro u hu
  have hx := hu (0,1)
  have hy := hu (1,0)
  rw [area_slots] at hx hy
  apply Prod.ext
  · change u.1 = 0
    linarith
  · change u.2 = 0
    linarith

private theorem area_closed (p : P) : markedExteriorTwo B p = 0 := by
  change markedExteriorTwo (fun _ : P => area) p = 0
  rw [markedExteriorTwo,fderiv_const_apply]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ P ℝ)

private theorem comparison_actual : (comparison : P → P) = markedAffineJet A := by
  funext p
  change p = (p.1,0) + (0,p.2)
  apply Prod.ext
  · change p.1 = p.1 + 0
    rw [add_zero]
  · change p.2 = 0 + p.2
    rw [zero_add]

private theorem δ_zero (p : P) : δ p = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  have he : fderiv ℝ comparison p = ContinuousLinearMap.id ℝ P := fderiv_id
  change area ((fderiv ℝ comparison p) ∘ v) - area v = 0
  rw [he]
  exact sub_self _

private theorem α_zero (p : P) : α p = 0 := by
  have hz (t : ℝ) : markedRadialIntegrand δ (p,t) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [markedRadialIntegrand_apply,δ_zero]
    rfl
  change limUnder atTop (fun n : ℕ =>
    meshAverage (fun t => markedRadialIntegrand δ (p,t)) (n+1)) = _
  have he : (fun n : ℕ => meshAverage (fun t => markedRadialIntegrand δ (p,t)) (n+1)) =
      fun _ => (0 : Cov) := by
    funext n
    simp only [meshAverage,hz,Finset.sum_const_zero,smul_zero]
  rw [he]
  exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Cov)) atTop (𝓝 0)).limUnder_eq

private theorem F_zero (p : P) (t : ℝ) : F (p,t) = 0 :=
  markedRelativeMoserVector_zero B δ α (α_zero p)

private theorem flat_honest_curve (p : P) : markedUnitCurveSolves F (fun _ => p) := by
  intro t _
  rw [F_zero p t]
  exact (hasDerivAt_const t p).hasDerivWithinAt

private abbrev G := Equiv.Perm (Fin 2)
local instance : TopologicalSpace G := ⊥
local instance : DiscreteTopology G := ⟨rfl⟩

private def sg : G →* ℝ ≃L[ℝ] ℝ :=
  (ContinuousLinearEquiv.smulLeft (G := ℝˣ) (R₁ := ℝ) (M₁ := ℝ)).comp
    ((Units.map (Int.castRingHom ℝ).toMonoidHom).comp Equiv.Perm.sign)

private theorem sgApply (g : G) (x : ℝ) :
    sg g x = ((↑(Equiv.Perm.sign g) : ℤ) : ℝ) * x := rfl

private theorem sgSwap (x : ℝ) : sg (Equiv.swap (0 : Fin 2) 1) x = -x := by
  rw [sgApply,Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp

private theorem sgCont : Continuous (fun q : G × ℝ => sg q.1 q.2) :=
  continuous_prod_of_discrete_left.mpr (fun g => (sg g).continuous)

private theorem B_inv (g : G) (p u v : P) :
    B (splitLinearRepresentation sg sg g p)
      ![splitLinearRepresentation sg sg g u,splitLinearRepresentation sg sg g v] =
      B p ![u,v] := by
  simp only [B,area_slots,splitLinearRepresentation_apply,sgApply]
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [h]

private theorem data_ : MarkedActualMoserPencilData sg sg comparison.source B δ α := by
  have hm (x : ℝ) (_ : (x,(0:ℝ)) ∈ comparison.source) :
      ContDiffAt ℝ ∞ (fun y => (A y : P →L[ℝ] P)) x ∧ (∀ t : ℝ, A x (t,0) = (t,0)) ∧
        (B (x,0)).compContinuousLinearMap (A x : P →L[ℝ] P) = B (x,0) := by
    refine ⟨?_,fun _ => rfl,rfl⟩
    change ContDiffAt ℝ ∞ (fun _ : ℝ => ContinuousLinearMap.id ℝ P) x
    exact contDiffAt_const
  exact actual_affine_window_smooth_relative_moser_pencil sg sg sg A comparison comparison_actual
    contDiff_id.contDiffOn (fun _ => mapsTo_univ _ _) (fun _ _ _ => rfl)
    B B contDiffOn_const contDiffOn_const (fun p _ => area_closed p) (fun p _ => area_closed p)
    (fun g p _ => B_inv g p) (fun g p _ => B_inv g p) hm (fun _ _ => area_leftND)

local notation "RR" => (splitLinearRepresentation sg sg)
local notation "D" => (markedPencilLocus B δ (markedRadialCore comparison.source))

private def Δ (q : P) : Two := q.2 • area
private def a₁ (q : P) : Cov := -(q.2^2/2) • dx

private theorem testPencil_formula (t : ℝ) :
    markedAffinePencil B Δ ((0,1),t) = (1+t) • area := by
  change area + t • ((1:ℝ) • area) = (1+t) • area
  rw [one_smul,add_smul,one_smul]

-- Nonzero actual reversed contraction on the literal plane.
-- Calibration uses explicit δ and α, not a claim of existence.
example :
    (markedRelativeMoserVector (markedReversePencilBase B Δ) (-Δ) (-a₁) ((0,1),1/2)).2 =
      (1/3:ℝ) := by
  let q : P := (0,1)
  have hp : (q,(1/2:ℝ)) ∈ markedPencilLocus B Δ (univ : Set P) := by
    refine ⟨⟨mem_univ _,mem_univ _⟩,?_⟩
    apply (markedTwoLeftNondegenerate_iff _).1
    intro u hu
    apply area_leftND u
    intro v
    have h : markedAffinePencil B Δ (q,1/2) ![u,v] = 0 := hu v
    have hP : markedAffinePencil B Δ (q,1/2) = (1+(1/2:ℝ)) • area := testPencil_formula _
    rw [hP,ContinuousAlternatingMap.smul_apply,smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have h := markedRelativeMoserVector_contraction B Δ a₁ hp (1,0)
  have hP : markedAffinePencil B Δ (q,1/2) = (1+(1/2:ℝ)) • area := testPencil_formula _
  rw [hP,ContinuousAlternatingMap.smul_apply,smul_eq_mul,area_slots] at h
  let w := markedRelativeMoserVector B Δ a₁ (q,1/2)
  change (1+(1/2:ℝ))*(w.1*0-1*w.2) = -(-(1^2/2)*1) at h
  have hw : w.2 = -(1/3:ℝ) := by linarith
  change (markedRelativeMoserVector (markedReversePencilBase B Δ) (-Δ) (-a₁) (q,1/2)).2 = _
  rw [marked_reverse_relative_field_at_clock]
  have he : 1-(1/2:ℝ) = 1/2 := by norm_num
  rw [he]
  change -w.2 = (1/3:ℝ)
  rw [hw]
  ring

private abbrev FlatControl (r : ℝ) :=
  MarkedInvariantUnitCurveControl RR (0:P) r F D

private theorem flatControl_exists : ∃ r : ℝ, FlatControl r := by
  exact exists_actual_invariant_marked_unit_curve_control sg sg sgCont sgCont data_
    (x := 0) (mem_univ _) (fun g => map_zero (sg g))

private def offMark (r : ℝ) : P := (0,r/4)

private theorem offMark_entry {r : ℝ} (H : FlatControl r) :
    offMark r ∈ markedInvariantCurveEntry RR (0:P) r := by
  intro g
  change RR g (offMark r) ∈ Metric.ball (0:P) (r/2)
  rw [Metric.mem_ball,dist_eq_norm,sub_zero,splitLinearRepresentation_apply]
  change ‖(sg g 0,sg g (r/4))‖ < r/2
  rw [map_zero,Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _),Real.norm_eq_abs,sgApply]
  have hs : (0:ℝ) ≤ r/4 := by linarith only [H.radiusPos]
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h
  · simp only [h,Int.cast_one,Units.val_one,one_mul,abs_of_nonneg hs]
    linarith only [H.radiusPos]
  · simp only [h,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_one_mul,abs_neg,abs_of_nonneg hs]
    linarith only [H.radiusPos]

-- Genuine original flat geometry with an actual supplied
-- off-mark solution. No assumed ambient full family is used
-- outside this literal original flat example.
example :
    ∃ r : ℝ, (offMark r).2 ≠ 0 ∧
      EqOn (markedClockSplice (1/3) (fun _ => offMark r) (fun _ => offMark r))
        (fun _ => offMark r) I ∧
      ∀ t ∈ I, (offMark r,t) ∈ markedPencilLocus (markedReversePencilBase B δ) (-δ)
        (markedRadialCore comparison.source) := by
  obtain ⟨r,H⟩ := flatControl_exists
  let p := offMark r
  let S := markedInvariantCurveEntry RR (0:P) r
  let Γ : P → ℝ → P := fun q _ => q
  have hp : p ∈ S := offMark_entry H
  have hSel (q : P) (_ : q ∈ S) : markedUnitCurveSolves F (Γ q) := flat_honest_curve q
  have hf : markedUnitCurveSolves F (fun _ : ℝ => p) := flat_honest_curve p
  have hl : Icc (0:ℝ) (1/3) ⊆ I := Icc_subset_Icc (by norm_num) (by norm_num)
  have hr : Icc (1/3:ℝ) 1 ⊆ I := Icc_subset_Icc (by norm_num) (by norm_num)
  have hL : markedCurveSolvesOn F (fun _ => p) (Icc 0 (1/3)) :=
    fun t ht => (hf t (hl ht)).mono hl
  have hR : markedCurveSolvesOn F (fun _ => p) (Icc (1/3) 1) :=
    fun t ht => (hf t (hr ht)).mono hr
  have hh := actual_marked_chosen_evaluation_splice (R := RR) (c := (0:P)) (r := r)
    (U := markedRadialCore comparison.source) (B := B) (δ := δ) (α := α) H
    (S := S) (Γ := Γ) (Subset.rfl (s := S)) hSel (fun _ _ => rfl)
    (p := p) hp (b := 1/3) (by norm_num)
    (γ := fun _ => p) (η := fun _ => p) hL hR rfl rfl
  refine ⟨r,by dsimp [offMark]; linarith only [H.radiusPos],hh.2.1,?_⟩
  exact actual_marked_reversed_solution_stays (R := RR) (c := (0:P)) (r := r)
    (U := markedRadialCore comparison.source) (B := B) (δ := δ) (α := α) H
    (γ := fun _ => p) hf hp

#print axioms markedClockBetween_hasDerivAt
#print axioms marked_clock_between_solves
#print axioms marked_reverse_clock_solves_iff
#print axioms actual_marked_reverse_base_pullback
#print axioms marked_reverse_pencil_at_clock
#print axioms marked_reverse_pencil_locus_iff
#print axioms marked_reverse_primitive_exterior
#print axioms marked_reverse_relative_field_at_clock
#print axioms actual_marked_reversed_solution
#print axioms actual_marked_reversed_solution_stays
#print axioms marked_actual_closed_clock_splice_solves
#print axioms actual_marked_chosen_evaluation_splice

end Cannas.ActualCoisotropicAffine.RawSignedClockJoin
