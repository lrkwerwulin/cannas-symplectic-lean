import CannasHarness.CodexAIGCUnnumbered29QuotientMoment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
noncomputable section
open Set Topology
namespace CannasHarness.Delzant

variable {d n : ℕ}

private theorem ch29HalfspacePolytope_convex (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) :
    Convex ℝ (halfspacePolytope v bounds) := by
  intro u hu w hw a b ha hb hab j
  change dualProjection v (a • u + b • w) j ≤ bounds j
  have E : dualProjection v (a • u + b • w) j =
      a * dualProjection v u j + b * dualProjection v w j := by
    simp only [dualProjection, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  rw [E]
  calc
    _ ≤ a * bounds j + b * bounds j :=
      add_le_add (mul_le_mul_of_nonneg_left (hu j) ha) (mul_le_mul_of_nonneg_left (hw j) hb)
    _ = _ := by rw [← add_mul, hab, one_mul]

/-- Positive-real lift at every polytope point, allowing zero radii at the boundary. -/
def ch29NonnegativeRadiusLift (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (x : halfspacePolytope v bounds) : Fin d → ℂ :=
  fun i => (Real.sqrt ((bounds i - dualProjection v x.1 i) / Real.pi) : ℝ)

theorem ch29NonnegativeRadiusLift_moment (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (x : halfspacePolytope v bounds) :
    ambientMoment bounds (ch29NonnegativeRadiusLift v bounds x) = dualProjection v x.1 := by
  funext i
  have harg := div_nonneg (sub_nonneg.mpr (x.2 i)) Real.pi_pos.le
  change bounds i - Real.pi * ‖((Real.sqrt
      ((bounds i - dualProjection v x.1 i) / Real.pi) : ℝ) : ℂ)‖ ^ 2 = _
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt harg,
    mul_comm Real.pi, div_mul_cancel₀ _ Real.pi_ne_zero]
  ring

theorem ch29NonnegativeRadiusLift_continuous (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) :
    Continuous (ch29NonnegativeRadiusLift v bounds) := by
  refine continuous_pi fun i => ?_
  have hp : Continuous fun x : halfspacePolytope v bounds => dualProjection v x.1 i := by
    change Continuous fun x : halfspacePolytope v bounds => ∑ j : Fin n, x.1 j * (v i j : ℝ)
    exact continuous_finset_sum _ fun j _ => ((continuous_apply j).comp continuous_subtype_val).mul continuous_const
  exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    ((continuous_const.sub hp).div_const Real.pi))

/-- The actual zero level is filled by the real-radii lift and the existing
literal diagonal action, without selecting phases continuously. -/
def ch29FillZeroLevel (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) :
    (halfspacePolytope v bounds × (Fin d → Circle)) → zeroLevel v bounds :=
  fun xa => ⟨diagonalAction xa.2 (ch29NonnegativeRadiusLift v bounds xa.1),
    (ch29DiagonalAction_preserves_zeroLevel v bounds _ _).mpr
      ⟨xa.1.1,(ch29NonnegativeRadiusLift_moment v bounds xa.1).symm⟩⟩

theorem ch29FillZeroLevel_continuous (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) :
    Continuous (ch29FillZeroLevel v bounds) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  change Continuous (fun xa : halfspacePolytope v bounds × (Fin d → Circle) =>
    (xa.2 i : ℂ) * ch29NonnegativeRadiusLift v bounds xa.1 i)
  apply Continuous.mul
  · exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  · exact (continuous_apply i).comp ((ch29NonnegativeRadiusLift_continuous v bounds).comp continuous_fst)

theorem ch29FillZeroLevel_surjective (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) :
    Function.Surjective (ch29FillZeroLevel v bounds) := by
  intro z
  obtain ⟨x,hx⟩ := z.2
  have hX : x ∈ halfspacePolytope v bounds := by
    intro i
    change dualProjection v x i ≤ bounds i
    rw [congrFun hx i]
    change bounds i - Real.pi * ‖z.1 i‖ ^ 2 ≤ bounds i
    exact sub_le_self _ (by positivity)
  let xx : halfspacePolytope v bounds := ⟨x,hX⟩
  obtain ⟨a,ha⟩ := (ch29AmbientMoment_eq_iff_diagonalOrbit bounds
      (ch29NonnegativeRadiusLift v bounds xx) z.1).mp
    ((ch29NonnegativeRadiusLift_moment v bounds xx).trans hx)
  exact ⟨(xx,a),Subtype.ext ha⟩

/-- Connectivity includes points on every face. No freeness or Delzant
condition is needed beyond nonemptiness of the actual convex polytope. -/
theorem ch29ZeroLevel_pathConnectedSpace (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hne : (halfspacePolytope v bounds).Nonempty) :
    PathConnectedSpace (zeroLevel v bounds) := by
  letI : PathConnectedSpace (halfspacePolytope v bounds) :=
    isPathConnected_iff_pathConnectedSpace.mp ((ch29HalfspacePolytope_convex v bounds).isPathConnected hne)
  letI : PathConnectedSpace Circle := Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  letI : PathConnectedSpace (halfspacePolytope v bounds × (Fin d → Circle)) :=
    { nonempty := ⟨⟨⟨hne.choose,hne.choose_spec⟩,1⟩⟩
      joined := fun x y ↦ ⟨(PathConnectedSpace.somePath x.1 y.1).prod
        (Path.pi fun i ↦ PathConnectedSpace.somePath (x.2 i) (y.2 i))⟩ }
  exact (ch29FillZeroLevel_surjective v bounds).pathConnectedSpace (ch29FillZeroLevel_continuous v bounds)

/-- The actual kernel-orbit quotient, with the existing quotient topology, is path connected. -/
theorem ch29KernelOrbitQuotient_pathConnectedSpace (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hne : (halfspacePolytope v bounds).Nonempty) :
    PathConnectedSpace (ch29KernelOrbitQuotient v bounds) := by
  letI := ch29ZeroLevel_pathConnectedSpace v bounds hne
  infer_instance

/-- Compactness of the actual orbit quotient, directly through the same global fill. -/
theorem ch29KernelOrbitQuotient_compactSpace (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hc : IsCompact (halfspacePolytope v bounds)) :
    CompactSpace (ch29KernelOrbitQuotient v bounds) := by
  letI : CompactSpace (halfspacePolytope v bounds) := isCompact_iff_compactSpace.mp hc
  let f : (halfspacePolytope v bounds × (Fin d → Circle)) → ch29KernelOrbitQuotient v bounds :=
    Quotient.mk (ch29KernelOrbitSetoid v bounds) ∘ ch29FillZeroLevel v bounds
  have hs : Function.Surjective f := Quotient.mk_surjective.comp (ch29FillZeroLevel_surjective v bounds)
  have hf : Continuous f := continuous_quotient_mk'.comp (ch29FillZeroLevel_continuous v bounds)
  refine ⟨?_⟩
  rw [← hs.range_eq, ← image_univ]
  exact isCompact_univ.image hf

/-- The topological conclusions for the standard Delzant hypothesis,
without a separate nonemptiness or compactness input. -/
theorem ch29KernelOrbitQuotient_compact_pathConnected_of_delzant
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hD : IsDelzant (halfspacePolytope v bounds)) :
    CompactSpace (ch29KernelOrbitQuotient v bounds) ∧
      PathConnectedSpace (ch29KernelOrbitQuotient v bounds) := by
  obtain ⟨s, hs, he⟩ := hD.1
  refine ⟨ch29KernelOrbitQuotient_compactSpace v bounds ?_,
    ch29KernelOrbitQuotient_pathConnectedSpace v bounds ?_⟩
  · rw [he]
    exact s.finite_toSet.isCompact_convexHull ℝ
  · rw [he]
    exact (Finset.coe_nonempty.mpr hs).convexHull

end CannasHarness.Delzant

#print axioms CannasHarness.Delzant.ch29NonnegativeRadiusLift_moment
#print axioms CannasHarness.Delzant.ch29NonnegativeRadiusLift_continuous
#print axioms CannasHarness.Delzant.ch29FillZeroLevel_continuous
#print axioms CannasHarness.Delzant.ch29FillZeroLevel_surjective
#print axioms CannasHarness.Delzant.ch29ZeroLevel_pathConnectedSpace
#print axioms CannasHarness.Delzant.ch29KernelOrbitQuotient_pathConnectedSpace
#print axioms CannasHarness.Delzant.ch29KernelOrbitQuotient_compactSpace
#print axioms CannasHarness.Delzant.ch29KernelOrbitQuotient_compact_pathConnected_of_delzant
