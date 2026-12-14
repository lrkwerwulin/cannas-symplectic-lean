import CannasHarness.HW23ActualFiniteOrderRigidity

/-! At a genuine fixed point of the original surface action that is
free outside finitely many fixed points, both signs of weight are
allowed but its magnitude is one. The tangent action's freeness
is deduced, not assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Function Filter Topology ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFiniteOrderRigidity
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

local instance : ChartedSpace ℝ RadianCircle :=
  actualAddCircleChartedSpace _ Real.two_pi_pos
local instance : IsManifold 𝓘(ℝ,ℝ) ∞ RadianCircle :=
  actualAddCircle_isManifold _ Real.two_pi_pos

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
/-- The actual points fixed by the whole original radian circle. -/
def actualSurfaceFixedSet (M : Type*) [AddAction RadianCircle M] : Set M :=
  {q : M | ∀ g : RadianCircle, g +ᵥ q = q}

variable (p : M) (hA : FiniteActionSmooth (E := E) (M := M))
  (hFix : ∀ g : RadianCircle, g +ᵥ p = p) (e : E ≃ₗᵢ[ℝ] ℂ)
  (hFinite : (actualSurfaceFixedSet M).Finite)
  (hFree : ∀ q ∉ actualSurfaceFixedSet M, ∀ g : RadianCircle, g +ᵥ q = q → g = 0)

omit [IsManifold IE ∞ M] in
include e hFinite in
private theorem exists_moving_in_neighborhood (U : Set M) (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ q ∈ U, q ∉ actualSurfaceFixedSet M := by
  let c := chartAt E p
  have hp : p ∈ c.source := mem_chart_source E p
  let A := c '' (U ∩ c.source)
  have hAopen : IsOpen A :=
    c.isOpen_image_of_subset_source (hU.inter c.open_source) inter_subset_right
  have hpA : c p ∈ A := ⟨p,⟨hpU,hp⟩,rfl⟩
  let B := (e : E → ℂ) '' A
  have hBopen : IsOpen B := e.toHomeomorph.isOpenMap A hAopen
  have hpB : e (c p) ∈ B := ⟨c p,hpA,rfl⟩
  have hInf : B.Infinite := infinite_of_mem_nhds (e (c p)) (hBopen.mem_nhds hpB)
  by_contra! hnone
  apply hInf
  exact ((hFinite.subset (fun _ hq => hnone _ hq.1)).image c).image (e : E → ℂ)

include e hA hFix hFinite hFree in
/-- Finite cyclic tangent kernel is trivial for the actual given
surface action, deduced from the true fixed and free loci. -/
theorem actualSurface_finiteTangentKernel_trivial (g : RadianCircle)
    (n : ℕ) (hn : n ≠ 0) (hOrder : n • g = 0)
    (ht : FiniteFixedTangentId (E := E) p g) : g = 0 := by
  letI : CompleteSpace E := e.toIsometryEquiv.completeSpace
  obtain ⟨U,hU,hpU,hfix,_⟩ :=
    finiteOrderCircleElement_fixes_open_of_tangentId p hA g (hFix g) ht n hn hOrder
  obtain ⟨q,hq,hMoving⟩ := exists_moving_in_neighborhood p e hFinite U hU hpU
  exact hFree q hMoving g (hfix q hq)

private theorem actualRadianPi_ne_zero : (Real.pi : RadianCircle) ≠ 0 := by
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  intro h0
  exact Real.pi_ne_zero ((AddCircle.coe_eq_zero_iff_of_mem_Ico
    (show Real.pi ∈ Ico 0 (2 * Real.pi) from ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩)).mp h0)

private theorem actualRadianPi_two_smul : (2 : ℕ) • (Real.pi : RadianCircle) = 0 := by
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul]
  simpa only [Nat.cast_ofNat] using (AddCircle.coe_period (2 * Real.pi))

private theorem actualRadianPositiveSubperiod_smul (m : ℕ) (hm : m ≠ 0) :
    m • ((2 * Real.pi / (m : ℝ) : ℝ) : RadianCircle) = 0 := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul,
    show (m : ℝ) * (2 * Real.pi / (m : ℝ)) = 2 * Real.pi by field_simp]
  exact AddCircle.coe_period (2 * Real.pi)

include hA hFix hFinite hFree in
/-- A primitive signed tangent weight for the original surface action.
The actual invariant tangent metric is supplied, but neither a
linearizing chart nor freeness of its tangent action is supplied. -/
theorem actualSurface_orientedTangent_primitiveWeight
    (hNorm : ∀ (g : RadianCircle) (v : E), ‖actualFixedTangent IE p g v‖ = ‖v‖) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
      (∀ (t : ℝ) v, e (actualFixedTangent IE p (t : RadianCircle) v) =
        Complex.exp ((n : ℂ) * Complex.I * (t : ℂ)) * e v) ∧
      ∀ v, HasDerivAt (fun t : ℝ => e (actualFixedTangent IE p (t : RadianCircle) v))
        ((n : ℂ) * Complex.I * e v) 0 := by
  obtain ⟨n,he,hd⟩ := actualFixedTangentPlane_signedIntegerWeight IE p hA hFix e hNorm
  have hKer (t : ℝ) (ht : Complex.exp ((n : ℂ) * Complex.I * (t : ℂ)) = 1) :
      FiniteFixedTangentId (E := E) p (t : RadianCircle) := by
    change actualFixedTangent IE p (t : RadianCircle) = ContinuousLinearMap.id ℝ E
    apply ContinuousLinearMap.ext
    intro v
    apply e.injective
    rw [ContinuousLinearMap.id_apply,he,ht,one_mul]
  have hn : n ≠ 0 := by
    intro hz
    have hid := hKer Real.pi (by simp [hz])
    exact actualRadianPi_ne_zero (actualSurface_finiteTangentKernel_trivial p hA hFix e hFinite hFree
      (Real.pi : RadianCircle) 2 (by decide) actualRadianPi_two_smul hid)
  let m := n.natAbs
  let t := 2 * Real.pi / (m : ℝ)
  have hm : m ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hr : (m : ℝ) * t = 2 * Real.pi := by dsimp [t]; field_simp
  have hExpFor (j : ℤ) (hj : (n : ℝ) * t = (j : ℝ) * (2 * Real.pi)) :
      Complex.exp ((n : ℂ) * Complex.I * (t : ℂ)) = 1 := by
    have hjc : (n : ℂ) * (t : ℂ) = (j : ℂ) * (2 * (Real.pi : ℂ)) := by
      exact_mod_cast hj
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨j,?_⟩
    calc
      (n : ℂ) * Complex.I * (t : ℂ) = ((n : ℂ) * (t : ℂ)) * Complex.I := by ring
      _ = _ := by rw [hjc]; ring
  have hexp : Complex.exp ((n : ℂ) * Complex.I * (t : ℂ)) = 1 := by
    rcases Int.natAbs_eq n with h | h
    · have h' : (n : ℝ) = (m : ℝ) := by
        simpa only [Int.cast_natCast] using congrArg (fun k : ℤ => (k : ℝ)) h
      apply hExpFor 1
      rw [h',hr,Int.cast_one,one_mul]
    · have h' : (n : ℝ) = -(m : ℝ) := by
        simpa only [Int.cast_neg,Int.cast_natCast] using congrArg (fun k : ℤ => (k : ℝ)) h
      apply hExpFor (-1)
      rw [h',neg_mul,hr,Int.cast_neg,Int.cast_one,neg_mul,one_mul]
  have hOrd := actualRadianPositiveSubperiod_smul m hm
  have htg := actualSurface_finiteTangentKernel_trivial p hA hFix e hFinite hFree
    (t : RadianCircle) m hm hOrd (hKer t hexp)
  have hmOne : m = 1 := by
    by_contra hmne
    have hmgt : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    have htPos : 0 < t := div_pos Real.two_pi_pos (by linarith)
    have htl : t < 2 * Real.pi := div_lt_self Real.two_pi_pos hmgt
    letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    have ht0 := (AddCircle.coe_eq_zero_iff_of_mem_Ico
      (show t ∈ Ico 0 (2 * Real.pi) from ⟨htPos.le,htl⟩)).mp htg
    exact htPos.ne' ht0
  exact ⟨n,by simpa using (Int.natAbs_eq_iff.mp hmOne),he,hd⟩

#print axioms actualSurface_finiteTangentKernel_trivial
#print axioms actualSurface_orientedTangent_primitiveWeight
end CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
