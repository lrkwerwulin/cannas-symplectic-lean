import CannasHarness.Chapter19ActualAffineFirstOrderIntervals

/-! All finite forward solutions in the original chart agree on overlaps.
They give a single actual smooth path on their maximal forward domain.
The endpoint obstruction concerns its value at the specified time, never
a truncated local representative or a presumed complete flow. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch19ActualAffine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure ForwardPiece (U : Set E) (X : E → E) (a : ℝ) (p : E) where
  finish : ℝ
  time_pos : a < finish
  curve : ℝ → E
  initial : curve a = p
  solves : FieldPath U X a finish curve

def forwardDomain (U : Set E) (X : E → E) (a : ℝ) (p : E) : Set ℝ :=
  {t | ∃ C : ForwardPiece U X a p, t ∈ Icc a C.finish}

theorem forwardDomain_begins_at {U : Set E} {X : E → E} {a : ℝ} {p : E} :
    forwardDomain U X a p ⊆ Ici a := by
  rintro t ⟨C,hC⟩
  exact hC.1

theorem forwardDomain_ordConnected (U : Set E) (X : E → E) (a : ℝ) (p : E) :
    OrdConnected (forwardDomain U X a p) :=
  ⟨fun _ hl _ hr _ ht => by
    obtain ⟨C,hC⟩ := hr
    exact ⟨C,⟨(forwardDomain_begins_at hl).trans ht.1,ht.2.trans hC.2⟩⟩⟩

def forwardEval (U : Set E) (X : E → E) (a : ℝ) (p : E) (t : ℝ) : E := by
  classical
  exact if h : t ∈ forwardDomain U X a p then (Classical.choose h).curve t else p

theorem ForwardPiece.agree {U : Set E} {X : E → E} (hU : IsOpen U)
    (hX : ContDiffOn ℝ ∞ X U) {a : ℝ} {p : E} (C D : ForwardPiece U X a p)
    {t : ℝ} (hC : t ∈ Icc a C.finish) (hD : t ∈ Icc a D.finish) :
    C.curve t = D.curve t :=
  (C.solves.restrict (Icc_subset_Icc_right (min_le_left C.finish D.finish))).eqOn_initial hU hX
    (D.solves.restrict (Icc_subset_Icc_right (min_le_right C.finish D.finish)))
    (C.initial.trans D.initial.symm) ⟨hC.1,le_min hC.2 hD.2⟩

theorem forwardEval_eq_piece {U : Set E} {X : E → E} (hU : IsOpen U)
    (hX : ContDiffOn ℝ ∞ X U) {a : ℝ} {p : E} (C : ForwardPiece U X a p) {t : ℝ}
    (ht : t ∈ Icc a C.finish) :
    forwardEval U X a p t = C.curve t := by
  classical
  have h : t ∈ forwardDomain U X a p := ⟨C,ht⟩
  unfold forwardEval
  rw [dif_pos h]
  exact (Classical.choose h).agree hU hX C (Classical.choose_spec h) ht

theorem exists_forwardPiece [CompleteSpace E] {U : Set E} {X : E → E}
    (hU : IsOpen U) (hX : ContDiffOn ℝ ∞ X U) (a : ℝ) {p : E} (hp : p ∈ U) :
    Nonempty (ForwardPiece U X a p) := by
  obtain ⟨r,hr,γ,h₀,hγ⟩ := exists_centered_fieldPath hU hX a hp
  exact ⟨⟨a+r,by linarith,γ,h₀,hγ.restrict (Icc_subset_Icc_left (by linarith))⟩⟩

private theorem exists_piece_within_neighborhood {U : Set E} {X : E → E} {a : ℝ} {p : E}
    {t : ℝ} (ht : t ∈ forwardDomain U X a p) :
    ∃ C : ForwardPiece U X a p,
      t ∈ Icc a C.finish ∧ Icc a C.finish ∈ 𝓝[forwardDomain U X a p] t := by
  have ha : a ≤ t := forwardDomain_begins_at ht
  by_cases h : ∃ C : ForwardPiece U X a p, t < C.finish
  · obtain ⟨C,hC⟩ := h
    refine ⟨C,⟨ha,hC.le⟩,?_⟩
    have hn : Iio C.finish ∈ 𝓝[forwardDomain U X a p] t :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hC)
    exact Filter.mem_of_superset (inter_mem self_mem_nhdsWithin hn)
      (fun _ hs => ⟨forwardDomain_begins_at hs.1,hs.2.le⟩)
  · obtain ⟨C,hC⟩ := ht
    refine ⟨C,hC,?_⟩
    exact Filter.mem_of_superset self_mem_nhdsWithin <| by
      rintro s ⟨D,hD⟩
      exact ⟨hD.1,hD.2.trans ((le_of_not_gt (fun hh => h ⟨D,hh⟩)).trans hC.2)⟩

theorem forwardEval_actual_integral_curve {U : Set E} {X : E → E} (hU : IsOpen U)
    (hX : ContDiffOn ℝ ∞ X U) (a : ℝ) (p : E) :
    MapsTo (forwardEval U X a p) (forwardDomain U X a p) U ∧
      ContDiffOn ℝ ∞ (forwardEval U X a p) (forwardDomain U X a p) ∧
      ∀ t ∈ forwardDomain U X a p,
        HasDerivWithinAt (forwardEval U X a p) (X (forwardEval U X a p t))
          (forwardDomain U X a p) t := by
  have hloc (t : ℝ) (ht : t ∈ forwardDomain U X a p) :
      ∃ C : ForwardPiece U X a p, t ∈ Icc a C.finish ∧
        Icc a C.finish ∈ 𝓝[forwardDomain U X a p] t ∧
        forwardEval U X a p =ᶠ[𝓝[forwardDomain U X a p] t] C.curve := by
    obtain ⟨C,hC,hn⟩ := exists_piece_within_neighborhood ht
    exact ⟨C,hC,hn,Filter.Eventually.mono hn (fun _ hs => forwardEval_eq_piece hU hX C hs)⟩
  refine ⟨?_,?_,?_⟩
  · intro t ht
    obtain ⟨C,hC⟩ := ht
    rw [forwardEval_eq_piece hU hX C hC]
    exact C.solves.inChart hC
  · intro t ht
    obtain ⟨C,hC,hn,he⟩ := hloc t ht
    exact ((C.solves.smooth t hC).mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq he
      (forwardEval_eq_piece hU hX C hC)
  · intro t ht
    obtain ⟨C,hC,hn,he⟩ := hloc t ht
    rw [forwardEval_eq_piece hU hX C hC]
    exact ((C.solves.derivative t hC).mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq he
      (forwardEval_eq_piece hU hX C hC)

theorem original_affine_maximal_forward_endpoint [FiniteDimensional ℝ E]
    {P : E → ℝ} {A : E → Dual E} {U : Set E}
    (hU : IsOpen U) (hP : ContDiffOn ℝ ∞ P U) (hA : ContDiffOn ℝ ∞ A U)
    (hK : Nonsingular U A) (a : ℝ) {p : E} (hp : p ∈ U) :
    let X := bookField P A
    let D := forwardDomain U X a p
    let ζ := forwardEval U X a p
    a ∈ D ∧ OrdConnected D ∧ MapsTo ζ D U ∧ ContDiffOn ℝ ∞ ζ D ∧ ζ a = p ∧
      (∀ t ∈ D, HasDerivWithinAt ζ (X (ζ t)) D t) ∧
      ∀ b > a, ∀ q : E, (∃ γ : ℝ → E, γ a = p ∧ γ b = q ∧ BookPath U P A a b γ) ↔
        b ∈ D ∧ ζ b = q := by
  dsimp only
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let X := bookField P A
  have hX := bookField_contDiffOn hU hP hA hK
  obtain ⟨C⟩ := exists_forwardPiece hU hX a hp
  have hC₀ : a ∈ Icc a C.finish := ⟨le_rfl,C.time_pos.le⟩
  obtain ⟨hm,hsm,hd⟩ := forwardEval_actual_integral_curve hU hX a p
  refine ⟨⟨C,hC₀⟩,forwardDomain_ordConnected U X a p,hm,hsm,
    (forwardEval_eq_piece hU hX C hC₀).trans C.initial,hd,?_⟩
  intro b hb q
  constructor
  · rintro ⟨γ,hγp,hγq,hγ⟩
    let B : ForwardPiece U X a p := ⟨b,hb,γ,hγp,(bookPath_iff_fieldPath hU hP hA hK hb).mp hγ⟩
    have hbB : b ∈ Icc a B.finish := ⟨hb.le,le_rfl⟩
    exact ⟨⟨B,hbB⟩,(forwardEval_eq_piece hU hX B hbB).trans hγq⟩
  · rintro ⟨⟨B,hB⟩,hq⟩
    refine ⟨B.curve,B.initial,(forwardEval_eq_piece hU hX B hB).symm.trans hq,?_⟩
    exact (bookPath_iff_fieldPath hU hP hA hK hb).mpr
      (B.solves.restrict (Icc_subset_Icc_right hB.2))

/-- In particular a point not on the actual forward trajectory cannot be
an endpoint of any smooth solution, whatever finite positive time is chosen. -/
theorem original_affine_endpoint_off_trajectory [FiniteDimensional ℝ E]
    {P : E → ℝ} {A : E → Dual E} {U : Set E}
    (hU : IsOpen U) (hP : ContDiffOn ℝ ∞ P U) (hA : ContDiffOn ℝ ∞ A U)
    (hK : Nonsingular U A) {a b : ℝ} (hb : a < b) {p q : E} (hp : p ∈ U)
    (hq : q ∉ forwardEval U (bookField P A) a p '' forwardDomain U (bookField P A) a p) :
    ¬ ∃ γ : ℝ → E, γ a = p ∧ γ b = q ∧ BookPath U P A a b γ := by
  intro h
  have hbq := ((original_affine_maximal_forward_endpoint hU hP hA hK a hp).2.2.2.2.2.2 b hb q).mp h
  exact hq ⟨b,hbq.1,hbq.2⟩

#print axioms forwardEval_eq_piece
#print axioms forwardEval_actual_integral_curve
#print axioms original_affine_maximal_forward_endpoint
#print axioms original_affine_endpoint_off_trajectory

end CannasHarness.Smooth.Ch19ActualAffine
