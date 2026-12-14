import CannasHarness.Chapter18ActualDiscretePeriodShortest
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-! Subtract an integer multiple of the actual shortest vector to
put the coefficient in [0,1). This yields a bounded representative
of every bounded transverse point. The projected subgroup is
closed and discrete, and the exact longitudinal kernel is Z gamma. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7900000
noncomputable section
open Set Filter Function Topology Metric
namespace CannasHarness.Smooth.Ch18NativePeriodLattice

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (γ : V) (ℓ : V →L[ℝ] ℝ) (hℓ : ℓ γ = 1)

/-- The actual linear projection onto the kernel of the chosen
normalized real linear functional. It preserves that kernel pointwise. -/
def transverseProj : V →L[ℝ] ℓ.ker :=
  ((ContinuousLinearMap.id ℝ V) - ℓ.smulRight γ).codRestrict ℓ.ker (fun x => by
    change ℓ (x - ℓ x • γ) = 0
    rw [map_sub,map_smul,hℓ,smul_eq_mul,mul_one,sub_self])

theorem transverseProj_val (x : V) :
    ((transverseProj γ ℓ hℓ x : ℓ.ker) : V) = x-ℓ x • γ := rfl

theorem transverseProj_generator : transverseProj γ ℓ hℓ γ = 0 := by
  apply Subtype.ext
  change γ-ℓ γ • γ = 0
  rw [hℓ,one_smul,sub_self]

theorem transverseProj_section (y : ℓ.ker) : transverseProj γ ℓ hℓ y.val = y := by
  have hy : ℓ y.val = 0 := y.property
  apply Subtype.ext
  change y.val - ℓ y.val • γ = y.val
  rw [hy,zero_smul,sub_zero]

theorem transverseProj_eq_zero_iff (x : V) :
    transverseProj γ ℓ hℓ x = 0 ↔ x = ℓ x • γ := by
  constructor
  · intro h
    exact sub_eq_zero.mp (congrArg Subtype.val h)
  · intro h
    apply Subtype.ext
    exact sub_eq_zero.mpr h

include γ hℓ in
theorem transverseProj_dim [FiniteDimensional ℝ V] :
    Module.finrank ℝ ℓ.ker + 1 = Module.finrank ℝ V := by
  have hS : Surjective ℓ := fun r => ⟨r • γ,by rw [map_smul,hℓ,smul_eq_mul,mul_one]⟩
  have h := LinearMap.finrank_range_add_finrank_ker ℓ.toLinearMap
  rw [LinearMap.range_eq_top.mpr hS,finrank_top,Module.finrank_self] at h
  exact (Nat.add_comm _ _).trans h

/-- Use the real floor; membership in the same original subgroup is
proved separately by the integer-smul equality. -/
def floorReduce (x : V) : V := x - (⌊ℓ x⌋ : ℝ) • γ

omit hℓ in
theorem floorReduce_mem (Γ : AddSubgroup V) (hγ : γ ∈ Γ) {x : V} (hx : x ∈ Γ) :
    floorReduce γ ℓ x ∈ Γ := by
  change x - (⌊ℓ x⌋ : ℝ) • γ ∈ Γ
  rw [Int.cast_smul_eq_zsmul ℝ]
  exact Γ.sub_mem hx (Γ.zsmul_mem hγ _)

theorem floorReduce_projection (x : V) :
    transverseProj γ ℓ hℓ (floorReduce γ ℓ x) = transverseProj γ ℓ hℓ x := by
  change transverseProj γ ℓ hℓ (x - (⌊ℓ x⌋ : ℝ) • γ) = _
  rw [map_sub,map_smul,transverseProj_generator,smul_zero,sub_zero]

omit hℓ in
theorem floorFraction_nonneg (x : V) : 0 ≤ ℓ x - (⌊ℓ x⌋ : ℝ) :=
  sub_nonneg.mpr (Int.floor_le _)

omit hℓ in
theorem floorFraction_lt_one (x : V) : ℓ x - (⌊ℓ x⌋ : ℝ) < 1 := by
  linarith [Int.lt_floor_add_one (ℓ x)]

theorem floorReduce_decompose (x : V) :
    floorReduce γ ℓ x = (transverseProj γ ℓ hℓ x).val +
      (ℓ x - (⌊ℓ x⌋ : ℝ)) • γ := by
  change x - (⌊ℓ x⌋ : ℝ) • γ = (x - ℓ x • γ) + (ℓ x - (⌊ℓ x⌋ : ℝ)) • γ
  rw [sub_smul,sub_eq_add_neg,sub_eq_add_neg,sub_eq_add_neg]
  abel

/-- A bound on the transverse point yields an actual bounded original
representative of its entire projected period class. -/
theorem floorReduce_norm_le (x : V) :
    ‖floorReduce γ ℓ x‖ ≤ ‖transverseProj γ ℓ hℓ x‖ + ‖γ‖ := by
  rw [floorReduce_decompose γ ℓ hℓ x]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (floorFraction_nonneg ℓ x)]
  exact mul_le_of_le_one_left (norm_nonneg γ) (le_of_lt (floorFraction_lt_one ℓ x))

/-- Minimality of the shortest nonzero period identifies the exact
kernel inside the actual original subgroup with the integer line. -/
theorem transverse_kernel_integer (Γ : AddSubgroup V) (hγ : γ ∈ Γ) (hγ0 : γ ≠ 0)
    (hs : ∀ x : V, x ∈ Γ → x ≠ 0 → ‖γ‖ ≤ ‖x‖) (x : V) (hx : x ∈ Γ) :
    transverseProj γ ℓ hℓ x = 0 ↔ ∃ m : ℤ, x = m • γ := by
  constructor
  · intro h
    let u := floorReduce γ ℓ x
    have huΓ : u ∈ Γ := floorReduce_mem γ ℓ Γ hγ hx
    have hu : u = (ℓ x - (⌊ℓ x⌋ : ℝ)) • γ := by
      change floorReduce γ ℓ x = _
      rw [floorReduce_decompose γ ℓ hℓ x,h,Submodule.coe_zero,zero_add]
    have hlt : ‖u‖ < ‖γ‖ := by
      rw [hu,norm_smul,Real.norm_eq_abs,abs_of_nonneg (floorFraction_nonneg ℓ x)]
      exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hγ0) (floorFraction_lt_one ℓ x)
    have hU : u = 0 := by
      by_contra hn
      exact (not_lt_of_ge (hs u huΓ hn)) hlt
    refine ⟨⌊ℓ x⌋,?_⟩
    have hE : x - (⌊ℓ x⌋ : ℝ) • γ = 0 := hU
    rw [Int.cast_smul_eq_zsmul ℝ] at hE
    exact sub_eq_zero.mp hE
  · rintro ⟨m,rfl⟩
    rw [map_zsmul,transverseProj_generator,zsmul_zero]

def projectedGroup (Γ : AddSubgroup V) : AddSubgroup ℓ.ker :=
  Γ.map (transverseProj γ ℓ hℓ).toAddMonoidHom

theorem mem_projectedGroup (Γ : AddSubgroup V) (y : ℓ.ker) :
    y ∈ projectedGroup γ ℓ hℓ Γ ↔ ∃ x : V, x ∈ Γ ∧ transverseProj γ ℓ hℓ x = y := Iff.rfl

/-- Projected periods in each closed ball are the image of a finite
original compact intersection, using genuinely bounded lifts. -/
theorem projectedGroup_finite_closedBall [FiniteDimensional ℝ V] (Γ : AddSubgroup V)
    (hΓ : IsClosed (Γ : Set V)) [DiscreteTopology Γ] (hγ : γ ∈ Γ) (R : ℝ) :
    ((projectedGroup γ ℓ hℓ Γ : Set ℓ.ker) ∩ closedBall 0 R).Finite := by
  have hF := finite_inter_compact_of_closed_discrete hΓ (isCompact_closedBall (0:V) (R+‖γ‖))
  apply (hF.image (transverseProj γ ℓ hℓ)).subset
  rintro y ⟨hy,hyB⟩
  obtain ⟨x,hx,hxy⟩ := (mem_projectedGroup γ ℓ hℓ Γ y).mp hy
  have hyr : ‖y‖ ≤ R := by rwa [mem_closedBall,dist_zero_right] at hyB
  refine ⟨floorReduce γ ℓ x,⟨floorReduce_mem γ ℓ Γ hγ hx,?_⟩,?_⟩
  · rw [mem_closedBall,dist_zero_right]
    apply (floorReduce_norm_le γ ℓ hℓ x).trans
    rw [hxy]
    exact add_le_add_left hyr _
  · rw [floorReduce_projection γ ℓ hℓ x]
    exact hxy

/-- Closed discrete transverse subgroup under an actual normalized
projection. These are conclusions, not recursive hypotheses. -/
theorem projectedGroup_closed_discrete [FiniteDimensional ℝ V] (Γ : AddSubgroup V)
    (hΓ : IsClosed (Γ : Set V)) [DiscreteTopology Γ] (hγ : γ ∈ Γ) :
    IsClosed (projectedGroup γ ℓ hℓ Γ : Set ℓ.ker) ∧ DiscreteTopology (projectedGroup γ ℓ hℓ Γ) :=
  ⟨closed_of_finite_inter_closedBall _ (projectedGroup_finite_closedBall γ ℓ hℓ Γ hΓ hγ),
   discrete_of_finite_inter_closedBall _ (projectedGroup_finite_closedBall γ ℓ hℓ Γ hΓ hγ)⟩

#print axioms transverseProj_section
#print axioms transverseProj_dim
#print axioms floorReduce_mem
#print axioms floorReduce_projection
#print axioms transverse_kernel_integer
#print axioms projectedGroup_finite_closedBall
#print axioms projectedGroup_closed_discrete
end CannasHarness.Smooth.Ch18NativePeriodLattice
