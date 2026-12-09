import CannasHarness.CodexAIGCChapter24WeightedCircleCyclicAction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Cannas §24.5, PDF 158 / printed 150, block b005. Equip the cyclic
north disk model with the quotient of its own flat Euclidean metric. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Filter
open scoped Real Topology
namespace CannasHarness.Smooth.Ch24WeightedCircle

section FiniteIsometries

variable {G X : Type*} [Group G] [Fintype G] [MetricSpace X] [MulAction G X]

private def minDist (G : Type*) [Group G] [Fintype G] [MulAction G X] (x y : X) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun a : G => dist x (a • y))

private theorem minDist_le (x y : X) (g : G) : minDist G x y ≤ dist x (g • y) :=
  Finset.inf'_le _ (Finset.mem_univ g)

private theorem minDist_attained (x y : X) : ∃ g : G, minDist G x y = dist x (g • y) := by
  obtain ⟨g, -, hg⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a : G => dist x (a • y))
  exact ⟨g, hg⟩

private theorem minDist_self (x : X) : minDist G x x = 0 := by
  obtain ⟨g, hg⟩ := minDist_attained (G := G) x x
  exact le_antisymm (by simpa using minDist_le x x (1 : G)) (hg ▸ dist_nonneg)

variable (hI : ∀ g : G, ∀ x y : X, dist (g • x) (g • y) = dist x y)

include hI in
private theorem minDist_symm_le (x y : X) : minDist G x y ≤ minDist G y x := by
  obtain ⟨g, hg⟩ := minDist_attained (G := G) y x
  calc
    minDist G x y ≤ dist x (g⁻¹ • y) := minDist_le x y g⁻¹
    _ = dist (g • x) y := by
      rw [← hI g x (g⁻¹ • y), smul_smul, mul_inv_cancel, one_smul]
    _ = minDist G y x := (hg.trans (dist_comm _ _)).symm

include hI in
private theorem minDist_symm (x y : X) : minDist G x y = minDist G y x :=
  le_antisymm (minDist_symm_le hI x y) (minDist_symm_le hI y x)

private theorem minDist_smul_right (x y : X) (g : G) : minDist G x (g • y) = minDist G x y := by
  obtain ⟨a, ha⟩ := minDist_attained (G := G) x (g • y)
  obtain ⟨b, hb⟩ := minDist_attained (G := G) x y
  apply le_antisymm
  · calc
      minDist G x (g • y) ≤ dist x ((b * g⁻¹) • (g • y)) := minDist_le x _ _
      _ = minDist G x y := by rw [smul_smul, mul_assoc, inv_mul_cancel, mul_one, ← hb]
  · rw [ha, smul_smul]
    exact minDist_le x y (a * g)

include hI in
private theorem minDist_triangle (x y z : X) :
    minDist G x z ≤ minDist G x y + minDist G y z := by
  obtain ⟨a, ha⟩ := minDist_attained (G := G) x y
  obtain ⟨b, hb⟩ := minDist_attained (G := G) y z
  calc
    minDist G x z ≤ dist x ((a * b) • z) := minDist_le x z (a * b)
    _ = dist x (a • (b • z)) := by rw [mul_smul]
    _ ≤ dist x (a • y) + dist (a • y) (a • (b • z)) := dist_triangle _ _ _
    _ = minDist G x y + minDist G y z := by rw [hI, ← ha, ← hb]

private theorem minDist_zero_iff (x y : X) :
    minDist G x y = 0 ↔ MulAction.orbitRel G X x y := by
  change minDist G x y = 0 ↔ ∃ g : G, g • y = x
  constructor
  · intro h
    obtain ⟨g, hg⟩ := minDist_attained (G := G) x y
    exact ⟨g, (dist_eq_zero.mp (hg.symm.trans h)).symm⟩
  · rintro ⟨g, rfl⟩
    rw [← minDist_smul_right (g • y) y g, minDist_self]

private abbrev FiniteOrbitQuot (G X : Type*) [Group G] [MulAction G X] :=
  MulAction.orbitRel.Quotient G X

private def quotientDist : FiniteOrbitQuot G X → FiniteOrbitQuot G X → ℝ :=
  fun x y => Quotient.liftOn₂ x y (minDist G) (by
    intro a b c d hac hbd
    change (∃ g : G, g • c = a) at hac
    change (∃ g : G, g • d = b) at hbd
    obtain ⟨g,rfl⟩ := hac
    obtain ⟨j,rfl⟩ := hbd
    calc
      minDist G (g • c) (j • d) = minDist G (g • c) d := minDist_smul_right _ _ _
      _ = minDist G d (g • c) := minDist_symm hI _ _
      _ = minDist G d c := minDist_smul_right _ _ _
      _ = minDist G c d := minDist_symm hI _ _)

private theorem quotientDist_topology (s : Set (FiniteOrbitQuot G X)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, quotientDist hI x y < ε → y ∈ s := by
  rw [← (isQuotientMap_quotient_mk' (s := MulAction.orbitRel G X)).isCoinducing.isOpen_preimage]
  rw [Metric.isOpen_iff]
  constructor
  · intro hs q
    induction q using Quotient.inductionOn with
    | _ x =>
      intro hx
      obtain ⟨ε, hε, hball⟩ := hs x hx
      refine ⟨ε,hε,?_⟩
      intro q
      induction q using Quotient.inductionOn with
      | _ y =>
        change minDist G x y < ε → _
        intro h
        obtain ⟨g,hg⟩ := minDist_attained (G := G) x y
        have hmem : g • y ∈ Metric.ball x ε := by
          rw [Metric.mem_ball, dist_comm, ← hg]
          exact h
        have hm := hball hmem
        change Quotient.mk (MulAction.orbitRel G X) (g • y) ∈ s at hm
        have he : Quotient.mk (MulAction.orbitRel G X) (g • y) = Quotient.mk _ y :=
          Quotient.sound ⟨g,rfl⟩
        rwa [he] at hm
  · intro hs x hx
    obtain ⟨ε,hε,hball⟩ := hs (Quotient.mk _ x) hx
    refine ⟨ε,hε,?_⟩
    intro y hy
    apply hball (Quotient.mk _ y)
    change minDist G x y < ε
    have hy' : dist x y < ε := by simpa [dist_comm] using (Metric.mem_ball.mp hy)
    exact (by simpa using minDist_le x y (1 : G) : minDist G x y ≤ dist x y).trans_lt hy'

@[implicit_reducible]
private def finiteQuotientMetric : MetricSpace (FiniteOrbitQuot G X) :=
  MetricSpace.ofDistTopology (quotientDist hI)
    (fun x => Quotient.inductionOn x (minDist_self (G := G)))
    (fun x y => Quotient.inductionOn₂ x y (minDist_symm hI))
    (fun x y z => Quotient.inductionOn₃ x y z (minDist_triangle hI))
    (quotientDist_topology hI)
    (fun x y => Quotient.inductionOn₂ x y (fun a b he =>
      Quotient.sound ((minDist_zero_iff a b).mp he)))

end FiniteIsometries

abbrev CyclicDiskQuotient (k : ℕ) [NeZero k] (ξ : ℝ) :=
  MulAction.orbitRel.Quotient (Multiplicative (ZMod k)) (SliceDisk ξ)

theorem slice_cyclic_dist_smul (k : ℕ) [NeZero k] (ξ : ℝ)
    (g : Multiplicative (ZMod k)) (x y : SliceDisk ξ) :
    dist (g • x) (g • y) = dist x y := by
  let u : Circle := (cyclicRootEquiv k g).val
  change dist ((u : ℂ) * x.val) ((u : ℂ) * y.val) = dist x.val y.val
  rw [dist_eq_norm, ← mul_sub, norm_mul, Circle.norm_coe, one_mul, ← dist_eq_norm]

/-- The metric agrees definitionally with the existing orbit quotient topology. -/
@[implicit_reducible]
def flatCyclicQuotientMetric (k : ℕ) [NeZero k] (ξ : ℝ) :
    MetricSpace (CyclicDiskQuotient k ξ) :=
  finiteQuotientMetric (slice_cyclic_dist_smul k ξ)

abbrev northFlatDist (k : ℕ) [NeZero k] (ξ : ℝ)
    (x y : CyclicDiskQuotient k ξ) : ℝ :=
  @dist _ (flatCyclicQuotientMetric k ξ).toDist x y

theorem northFlatDist_mk (k : ℕ) [NeZero k] (ξ : ℝ) (x y : SliceDisk ξ) :
    northFlatDist k ξ (Quotient.mk _ x) (Quotient.mk _ y) =
      Finset.univ.inf' Finset.univ_nonempty
        (fun a : Multiplicative (ZMod k) => dist x (a • y)) := rfl

theorem northFlatDist_zero_iff (k : ℕ) [NeZero k] (ξ : ℝ) (x y : SliceDisk ξ) :
    northFlatDist k ξ (Quotient.mk _ x) (Quotient.mk _ y) = 0 ↔
      MulAction.orbitRel (circleRoots k) (SliceDisk ξ) x y :=
  (minDist_zero_iff (G := Multiplicative (ZMod k)) x y).trans
    (sliceCyclicAction_orbitRel_iff k ξ x y)

def cyclicRepresentativeAngle (k : ℕ) (a : Multiplicative (ZMod k)) : ℝ :=
  2 * π * (a.toAdd.val : ℝ) / k

private theorem cyclicRepresentativeAngle_exp (k : ℕ) [NeZero k]
    (a : Multiplicative (ZMod k)) :
    ((cyclicRootEquiv k a).val : ℂ) = (Circle.exp (cyclicRepresentativeAngle k a) : ℂ) := by
  have ha : Multiplicative.ofAdd (((a.toAdd.val : ℤ)) : ZMod k) = a := by
    change (((a.toAdd.val : ℤ)) : ZMod k) = a.toAdd
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  have he := cyclicRootEquiv_exp k (a.toAdd.val : ℤ)
  rw [ha] at he
  rw [he, Circle.coe_exp]
  unfold cyclicRepresentativeAngle
  push_cast
  congr 1
  ring

private theorem dist_rotateSliceDisk_chord (ξ θ : ℝ) (w : SliceDisk ξ) :
    dist w (rotateSliceDisk ξ θ w) = ‖w.val‖ * ‖2 * Real.sin (θ / 2)‖ := by
  rw [dist_comm]
  change dist ((Circle.exp θ : ℂ) * w.val) w.val = _
  calc
    dist ((Circle.exp θ : ℂ) * w.val) w.val =
        ‖((Circle.exp θ : ℂ) - 1) * w.val‖ := by rw [dist_eq_norm, sub_mul, one_mul]
    _ = ‖w.val‖ * ‖2 * Real.sin (θ / 2)‖ := by
      rw [norm_mul, Circle.coe_exp, mul_comm (θ : ℂ),
        Complex.norm_exp_I_mul_ofReal_sub_one, mul_comm]

private theorem representative_chord (k : ℕ) [NeZero k] (ξ θ : ℝ)
    (w : SliceDisk ξ) (a : Multiplicative (ZMod k)) :
    dist w (a • rotateSliceDisk ξ θ w) =
      ‖w.val‖ * ‖2 * Real.sin ((cyclicRepresentativeAngle k a + θ) / 2)‖ := by
  have h : a • rotateSliceDisk ξ θ w =
      rotateSliceDisk ξ (cyclicRepresentativeAngle k a + θ) w := by
    apply Subtype.ext
    change ((cyclicRootEquiv k a).val : ℂ) * ((Circle.exp θ : ℂ) * w.val) =
      (Circle.exp (cyclicRepresentativeAngle k a + θ) : ℂ) * w.val
    rw [cyclicRepresentativeAngle_exp, Circle.exp_add, Circle.coe_mul, mul_assoc]
  rw [h, dist_rotateSliceDisk_chord]

/-- On the circle of radius |w|, the quotient distance is the finite minimum
of the Euclidean chords over the k angular representatives. -/
theorem northFlatDist_angular_chord (k : ℕ) [NeZero k] (ξ θ : ℝ) (w : SliceDisk ξ) :
    northFlatDist k ξ (Quotient.mk _ w) (Quotient.mk _ (rotateSliceDisk ξ θ w)) =
      Finset.univ.inf' Finset.univ_nonempty
        (fun a : Multiplicative (ZMod k) =>
          ‖w.val‖ * ‖2 * Real.sin ((cyclicRepresentativeAngle k a + θ) / 2)‖) := by
  rw [northFlatDist_mk]
  congr 1
  funext a
  exact representative_chord k ξ θ w a

/-- For sufficiently small angles on a noncentral circle, the identity
rotation actually realizes the quotient distance. -/
theorem northFlatDist_local_chord (k : ℕ) [NeZero k] (ξ : ℝ)
    (w : SliceDisk ξ) (hw : w.val ≠ 0) :
    ∀ᶠ θ in 𝓝 (0 : ℝ),
      northFlatDist k ξ (Quotient.mk _ w) (Quotient.mk _ (rotateSliceDisk ξ θ w)) =
        ‖w.val‖ * ‖2 * Real.sin (θ / 2)‖ := by
  let F := fun (a : Multiplicative (ZMod k)) (θ : ℝ) => dist w (a • rotateSliceDisk ξ θ w)
  have hcont (a : Multiplicative (ZMod k)) : Continuous (F a) := by
    simp_rw [F, representative_chord k ξ]
    exact continuous_const.mul
      ((continuous_const.mul (Real.continuous_sin.comp
        ((continuous_const.add continuous_id).div_const _))).norm)
  have hzero : rotateSliceDisk ξ 0 w = w := by
    apply Subtype.ext
    change (Circle.exp 0 : ℂ) * w.val = w.val
    rw [Circle.exp_zero, Circle.coe_one, one_mul]
  have hle : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ a, F 1 θ ≤ F a θ := by
    apply Filter.eventually_all.mpr
    intro a
    by_cases h : a = 1
    · subst a
      exact Eventually.of_forall fun _ => le_rfl
    · have hpos : F 1 0 < F a 0 := by
        change dist w ((1 : Multiplicative (ZMod k)) • rotateSliceDisk ξ 0 w) <
          dist w (a • rotateSliceDisk ξ 0 w)
        rw [hzero, one_smul, dist_self]
        exact dist_pos.mpr fun he =>
          (sliceCyclicAction_fixed_iff k ξ a w).mp he.symm |>.elim h hw
      exact ((hcont 1).continuousAt.eventually_lt (hcont a).continuousAt hpos).mono
        fun _ hθ => hθ.le
  filter_upwards [hle] with θ hθ
  rw [northFlatDist_mk, ← dist_rotateSliceDisk_chord]
  apply le_antisymm
  · change minDist (Multiplicative (ZMod k)) w (rotateSliceDisk ξ θ w) ≤ _
    simpa only [one_smul] using
      minDist_le w (rotateSliceDisk ξ θ w) (1 : Multiplicative (ZMod k))
  · apply Finset.le_inf'
    intro a _
    simpa only [F, one_smul] using hθ a

/-- The local metric speed of the angle coordinate in the flat quotient
is exactly its Euclidean radius, away from the common fixed point. -/
theorem northFlatDist_angular_speed (k : ℕ) [NeZero k] (ξ : ℝ)
    (w : SliceDisk ξ) (hw : w.val ≠ 0) :
    Tendsto (fun θ =>
      northFlatDist k ξ (Quotient.mk _ w) (Quotient.mk _ (rotateSliceDisk ξ θ w)) / ‖θ‖)
      (𝓝[≠] (0 : ℝ)) (𝓝 ‖w.val‖) := by
  have hsin : HasDerivAt (fun θ : ℝ => 2 * Real.sin (θ / 2)) 1 0 := by
    simpa using (((Real.hasDerivAt_sin (0 / 2)).comp 0
      ((hasDerivAt_id (0 : ℝ)).div_const 2)).const_mul 2)
  have ht : Tendsto (fun θ : ℝ => 2 * Real.sin (θ / 2) / θ) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using
      hsin.tendsto_slope_zero
  have hlim := ht.norm.const_mul ‖w.val‖
  rw [norm_one, mul_one] at hlim
  apply hlim.congr'
  filter_upwards [(northFlatDist_local_chord k ξ w hw).filter_mono nhdsWithin_le_nhds]
    with θ hθ
  change ‖w.val‖ * ‖2 * Real.sin (θ / 2) / θ‖ = _ / _
  rw [hθ, norm_div, mul_div_assoc]

/-- Distance from the vertex of the flat quotient is the original
Euclidean radius. -/
theorem northFlatDist_vertex_radius (k : ℕ) [NeZero k] (ξ : ℝ)
    (w o : SliceDisk ξ) (ho : o.val = 0) :
    northFlatDist k ξ (Quotient.mk _ w) (Quotient.mk _ o) = ‖w.val‖ := by
  rw [northFlatDist_mk]
  have h : (fun a : Multiplicative (ZMod k) => dist w (a • o)) = fun _ => ‖w.val‖ := by
    funext a
    rw [(sliceCyclicAction_fixed_iff k ξ a o).mpr (Or.inr ho)]
    change dist w.val o.val = _
    rw [ho, dist_zero_right]
  rw [h, Finset.inf'_const]

#print axioms northFlatDist_vertex_radius
#print axioms northFlatDist_local_chord
#print axioms northFlatDist_angular_speed
#print axioms northFlatDist_angular_chord
#print axioms slice_cyclic_dist_smul
#print axioms flatCyclicQuotientMetric
#print axioms northFlatDist_mk
#print axioms northFlatDist_zero_iff
end CannasHarness.Smooth.Ch24WeightedCircle
