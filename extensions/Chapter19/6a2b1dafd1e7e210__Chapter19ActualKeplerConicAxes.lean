import CannasHarness.Chapter19ActualKeplerFocusDirectrix

/-! The actual oriented Cartesian axes on the same Kepler
angular-momentum plane, with the native orthonormal basis. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

noncomputable section
open scoped BigOperators InnerProductSpace Matrix
namespace CannasHarness.Chapter19ActualKeplerRungeLenz
open Chapter19ActualInverseSquarePotential Chapter19ActualKeplerAngularMomentum
  Chapter19ActualKeplerRadialEnergy

/-- The new axis uses the very same Euclidean cross product and
signed orientation as the actual orbit-normal vector. -/
def actualKeplerTransverseAxis (L u : Position) : Position :=
  ‖L‖⁻¹ • angularMomentum L u

theorem actualKeplerTransverseAxis_mem_plane (L u : Position) :
    actualKeplerTransverseAxis L u ∈ orbitPlane L := by
  rw [orbitPlane_membership,actualKeplerTransverseAxis,real_inner_smul_right,
    real_inner_comm (angularMomentum L u) L,angularMomentum_perpendicular_position,mul_zero]

theorem actualKeplerTransverseAxis_norm {L u : Position}
    (hL : L ≠ 0) (huP : u ∈ orbitPlane L) (hu : ‖u‖ = 1) :
    ‖actualKeplerTransverseAxis L u‖ = 1 := by
  have hi := (orbitPlane_membership L u).1 huP
  have hq : ‖angularMomentum L u‖ ^ 2 = ‖L‖ ^ 2 := by
    rw [angularMomentum_norm_sq,hu,hi,one_pow,mul_one,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
  have hr := (sq_eq_sq₀ (norm_nonneg (angularMomentum L u)) (norm_nonneg L)).1 hq
  rw [actualKeplerTransverseAxis,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 (norm_pos_iff.mpr hL)),hr,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hL)]

theorem actualKeplerTransverseAxis_orthogonal (L u : Position) :
    ⟪u,actualKeplerTransverseAxis L u⟫_ℝ = 0 := by
  rw [actualKeplerTransverseAxis,real_inner_smul_right,real_inner_comm (angularMomentum L u) u,
    angularMomentum_perpendicular_momentum,mul_zero]

private theorem angularMomentum_axis_smul_right (u v : Position) (c : ℝ) :
    angularMomentum u (c • v) = c • angularMomentum u v := by
  rw [angularMomentum,angularMomentum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change orientedMinor u (c • v) (i+1) (i+2) • (PiLp.single 2 i (1:ℝ) : Position) =
    c • (orientedMinor u v (i+1) (i+2) • (PiLp.single 2 i (1:ℝ) : Position))
  rw [smul_smul]
  congr 1
  simp only [orientedMinor,PiLp.smul_apply,smul_eq_mul]
  ring

/-- The resulting orientation is exactly the original positive
angular momentum, not a basis merely up to the sign of its second axis. -/
theorem actualKeplerAxes_oriented {L u : Position} (huP : u ∈ orbitPlane L) (hu : ‖u‖ = 1) :
    angularMomentum u (actualKeplerTransverseAxis L u) = ‖L‖⁻¹ • L := by
  have hi := (orbitPlane_membership L u).1 huP
  rw [actualKeplerTransverseAxis,angularMomentum_axis_smul_right,actual_p_cross_angularMomentum,
    hi,hu,one_pow,one_smul,zero_smul,sub_zero]

private def actualKeplerAxisPair (L u : Position) (huP : u ∈ orbitPlane L) : Fin 2 → orbitPlane L :=
  ![⟨u,huP⟩, ⟨actualKeplerTransverseAxis L u,actualKeplerTransverseAxis_mem_plane L u⟩]

private theorem actualKeplerAxisPair_orthonormal {L u : Position}
    (hL : L ≠ 0) (huP : u ∈ orbitPlane L) (hu : ‖u‖ = 1) :
    Orthonormal ℝ (actualKeplerAxisPair L u huP) := by
  rw [actualKeplerAxisPair,orthonormal_vecCons_iff]
  refine ⟨hu,?_,?_⟩
  · intro i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    exact actualKeplerTransverseAxis_orthogonal L u
  · apply orthonormal_subsingleton_iff.2
    intro i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    exact actualKeplerTransverseAxis_norm hL huP hu

/-- Native orthonormal basis of the identical actual submodule.
The plane rank is the already verified rank of the true orbit. -/
def actualKeplerAxisBasis (L u : Position)
    (hL : L ≠ 0) (huP : u ∈ orbitPlane L) (hu : ‖u‖ = 1) :
    OrthonormalBasis (Fin 2) ℝ (orbitPlane L) :=
  let h := actualKeplerAxisPair_orthonormal hL huP hu
  OrthonormalBasis.mk h (h.linearIndependent.span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_fin,orbitPlane_finrank_two hL])).ge

theorem actualKeplerAxisBasis_values {L u : Position}
    (hL : L ≠ 0) (huP : u ∈ orbitPlane L) (hu : ‖u‖ = 1) :
    ((actualKeplerAxisBasis L u hL huP hu 0 : orbitPlane L) : Position) = u ∧
    ((actualKeplerAxisBasis L u hL huP hu 1 : orbitPlane L) : Position) = actualKeplerTransverseAxis L u := by
  let hh := actualKeplerAxisPair_orthonormal hL huP hu
  have hd : Fintype.card (Fin 2) = Module.finrank ℝ (orbitPlane L) := by
    rw [Fintype.card_fin,orbitPlane_finrank_two hL]
  have h : ⇑(actualKeplerAxisBasis L u hL huP hu) = actualKeplerAxisPair L u huP :=
    OrthonormalBasis.coe_mk hh (hh.linearIndependent.span_eq_top_of_card_eq_finrank hd).ge
  exact ⟨congrArg Subtype.val (congrFun h 0),congrArg Subtype.val (congrFun h 1)⟩

theorem actualKeplerAxisBasis_coordinates {L u : Position}
    (hL : L ≠ 0) (huP : u ∈ orbitPlane L) (hu : ‖u‖ = 1) (q : orbitPlane L) :
    let B := actualKeplerAxisBasis L u hL huP hu
    B.repr q 0 = ⟪u,(q : Position)⟫_ℝ ∧
    B.repr q 1 = ⟪actualKeplerTransverseAxis L u,(q : Position)⟫_ℝ := by
  let B := actualKeplerAxisBasis L u hL huP hu
  have hv := actualKeplerAxisBasis_values hL huP hu
  constructor
  · rw [B.repr_apply_apply,Submodule.coe_inner,hv.1]
  · rw [B.repr_apply_apply,Submodule.coe_inner,hv.2]

/-- The coordinates reconstruct the literal original ambient
phase position, not just a point on a model circle or conic. -/
theorem actualKeplerAxis_coordinates_reconstruct {L u q : Position}
    (hL : L ≠ 0) (huP : u ∈ orbitPlane L) (hu : ‖u‖ = 1) (hq : q ∈ orbitPlane L) :
    q = ⟪u,q⟫_ℝ • u + ⟪actualKeplerTransverseAxis L u,q⟫_ℝ • actualKeplerTransverseAxis L u := by
  let B := actualKeplerAxisBasis L u hL huP hu
  let Q : orbitPlane L := ⟨q,hq⟩
  have hr := B.sum_repr Q
  rw [Fin.sum_univ_two] at hr
  have hphys := congrArg (fun y : orbitPlane L => (y : Position)) hr
  change (B.repr Q 0) • ((B 0 : orbitPlane L) : Position) +
    (B.repr Q 1) • ((B 1 : orbitPlane L) : Position) = q at hphys
  have hc := actualKeplerAxisBasis_coordinates hL huP hu Q
  have ha := actualKeplerAxisBasis_values hL huP hu
  rw [hc.1,hc.2,ha.1,ha.2] at hphys
  exact hphys.symm

theorem actualKeplerAxis_norm_square {L u q : Position}
    (hL : L ≠ 0) (huP : u ∈ orbitPlane L) (hu : ‖u‖ = 1) (hq : q ∈ orbitPlane L) :
    ‖q‖^2 = ⟪u,q⟫_ℝ ^ 2 + ⟪actualKeplerTransverseAxis L u,q⟫_ℝ ^ 2 := by
  let B := actualKeplerAxisBasis L u hL huP hu
  let Q : orbitPlane L := ⟨q,hq⟩
  have hr := EuclideanSpace.real_norm_sq_eq (B.repr Q)
  rw [B.repr.norm_map,Fin.sum_univ_two] at hr
  have hc := actualKeplerAxisBasis_coordinates hL huP hu Q
  rw [hc.1,hc.2] at hr
  exact hr

#print axioms actualKeplerTransverseAxis_mem_plane
#print axioms actualKeplerTransverseAxis_norm
#print axioms actualKeplerTransverseAxis_orthogonal
#print axioms actualKeplerAxes_oriented
#print axioms actualKeplerAxisBasis_values
#print axioms actualKeplerAxisBasis_coordinates
#print axioms actualKeplerAxis_coordinates_reconstruct
#print axioms actualKeplerAxis_norm_square
end CannasHarness.Chapter19ActualKeplerRungeLenz
