import CannasHarness.Chapter24ActualWeightedTriplePivot
import Mathlib.Topology.Algebra.ConstMulAction

/-! Cannas da Silva §24.5, printed pp. 150–151. In the actual weighted
finite affine chart a genuine small affine ball separates the translated
sheets exactly up to the stabilizer of its chosen affine point. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000

noncomputable section
open Set Filter Function Topology

namespace CannasHarness.Chapter24ActualWeightedResidualBall

open Chapter24WeightedFiniteCoordinateChart

variable {n : ℕ}

@[reducible] def actualWeightedAffineStabilizer (w : Fin n → ℕ) (i : Fin n)
    (v : Transverse i) : Subgroup (Residual w i) :=
  letI := residualAction w i
  letI : SMul (Residual w i) (Transverse i) := (residualAction w i).toSMul
  MulAction.stabilizer (Residual w i) v

theorem actualWeightedAffineStabilizer_mem (w : Fin n → ℕ) (i : Fin n)
    (v : Transverse i) (g : Residual w i) :
    g ∈ actualWeightedAffineStabilizer w i v ↔ residualScale w i g v = v :=
  Iff.rfl

/-- The actual residual action is isometric for the true coordinate
sup metric: each coordinate multiplier has complex norm one. -/
theorem actualWeightedResidual_isometry (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (g : Residual w i) :
    Isometry (residualScale w i g) := by
  let c : ℂ := (g.val : ℂˣ)
  have hc : ‖c‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    ((mem_rootsOfUnity' (w i) g.val).mp g.property) hi.ne'
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_pi_def,dist_pi_def]
  have he :
      (fun t => nndist (residualScale w i g x t) (residualScale w i g y t)) =
        fun t => nndist (x t) (y t) := by
    funext t
    apply NNReal.eq
    change dist (c ^ w t.val * x t) (c ^ w t.val * y t) = dist (x t) (y t)
    rw [dist_eq_norm,dist_eq_norm,← mul_sub,norm_mul,norm_pow,hc,one_pow,one_mul]
  rw [he]

theorem actualWeightedResidualMk_continuous (w : Fin n → ℕ) (i : Fin n) :
    Continuous (residualMk w i) := by
  letI := residualAction w i
  letI : SMul (Residual w i) (Transverse i) := (residualAction w i).toSMul
  exact continuous_quot_mk

theorem actualWeightedResidualMk_isOpen (w : Fin n → ℕ) (i : Fin n) (hi : 0 < w i) :
    IsOpenMap (residualMk w i) := by
  letI := residualAction w i
  letI : SMul (Residual w i) (Transverse i) := (residualAction w i).toSMul
  letI : ContinuousConstSMul (Residual w i) (Transverse i) :=
    ⟨fun g => (actualWeightedResidual_isometry w i hi g).continuous⟩
  exact (MulAction.isOpenQuotientMap_quotientMk (Γ := Residual w i) (T := Transverse i)).isOpenMap

/-- This particular ball separates the nonfixing translates; helpers
below refer to this precise set, not to a new abstract chart. -/
def ActualWeightedResidualBallSeparates (w : Fin n → ℕ) (i : Fin n)
    (v : Transverse i) (r : ℝ) : Prop :=
  ∀ (g : Residual w i) (x : Transverse i), x ∈ Metric.ball v r →
    residualScale w i g x ∈ Metric.ball v r → g ∈ actualWeightedAffineStabilizer w i v

theorem actualWeightedResidualBall_exists (w : Fin n → ℕ) (i : Fin n) (hi : 0 < w i)
    (v : Transverse i) :
    ∃ r : ℝ, 0 < r ∧ ActualWeightedResidualBallSeparates w i v r := by
  let S : Set (Transverse i) := Set.range (fun g : Residual w i => residualScale w i g v)
  letI : Finite (Residual w i) := residual_finite w i hi
  have hS : S.Finite := Set.finite_range _
  have hD : (S \ {v}).Finite := hS.sdiff
  have hOpen : IsOpen (S \ {v})ᶜ := hD.isClosed.isOpen_compl
  have hv : v ∈ (S \ {v})ᶜ := fun h => h.2 rfl
  obtain ⟨a,ha,hB⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hv)
  refine ⟨a/2,by positivity,?_⟩
  intro g x hx hgx
  rw [actualWeightedAffineStabilizer_mem]
  by_contra hne
  have hIso := (actualWeightedResidual_isometry w i hi g).dist_eq v x
  have h₁ : dist (residualScale w i g v) (residualScale w i g x) < a/2 := by
    rw [hIso,dist_comm]
    exact hx
  have h₂ : dist (residualScale w i g x) v < a/2 := hgx
  have h₃ : dist (residualScale w i g v) v < a := by
    calc
      _ ≤ dist (residualScale w i g v) (residualScale w i g x) +
          dist (residualScale w i g x) v := dist_triangle _ _ _
      _ < a := by linarith
  have hOutside : residualScale w i g v ∈ (S \ {v})ᶜ :=
    hB (show residualScale w i g v ∈ Metric.ball v a from h₃)
  exact hOutside ⟨⟨g,rfl⟩,hne⟩

theorem actualWeightedResidualBall_stabilizer_mapsTo (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (v : Transverse i) (r : ℝ)
    (g : actualWeightedAffineStabilizer w i v) :
    MapsTo (residualScale w i g.val) (Metric.ball v r) (Metric.ball v r) := by
  intro x hx
  have hf : residualScale w i g.val v = v := g.property
  have he := (actualWeightedResidual_isometry w i hi g.val).dist_eq x v
  change dist (residualScale w i g.val x) v < r
  rw [hf] at he
  rw [he]
  exact hx

/-- The saturation is the union of the actual rotated affine balls. -/
theorem actualWeightedResidualBall_saturation (w : Fin n → ℕ) (i : Fin n)
    (v : Transverse i) (r : ℝ) :
    residualMk w i ⁻¹' (residualMk w i '' Metric.ball v r) =
      ⋃ g : Residual w i, residualScale w i g '' Metric.ball v r := by
  letI := residualAction w i
  letI : SMul (Residual w i) (Transverse i) := (residualAction w i).toSMul
  exact MulAction.quotient_preimage_image_eq_union_mul
    (G := Residual w i) (α := Transverse i) (Metric.ball v r)

theorem actualWeightedResidualBall_translate_inter_iff (w : Fin n → ℕ) (i : Fin n)
    (v : Transverse i) {r : ℝ} (hr : 0 < r) (hsep : ActualWeightedResidualBallSeparates w i v r)
    (g h : Residual w i) :
    ((residualScale w i g '' Metric.ball v r) ∩
      (residualScale w i h '' Metric.ball v r)).Nonempty ↔
        h⁻¹*g ∈ actualWeightedAffineStabilizer w i v := by
  letI := residualAction w i
  letI : SMul (Residual w i) (Transverse i) := (residualAction w i).toSMul
  constructor
  · rintro ⟨z,⟨x,hx,hxz⟩,⟨y,hy,hyz⟩⟩
    have hz : g • x = h • y := hxz.trans hyz.symm
    have he : (h⁻¹*g) • x = y := by
      rw [mul_smul,hz,inv_smul_smul]
    apply hsep (h⁻¹*g) x hx
    change (h⁻¹*g) • x ∈ Metric.ball v r
    rw [he]
    exact hy
  · intro hfix
    have hE : (h⁻¹*g) • v = v := hfix
    have hBase : g • v = h • v := by
      calc
        g • v = h • ((h⁻¹*g) • v) := by rw [mul_smul,smul_inv_smul]
        _ = h • v := congrArg (fun t : Transverse i => h • t) hE
    have hv : v ∈ Metric.ball v r := Metric.mem_ball_self hr
    exact ⟨g • v,⟨v,hv,rfl⟩,⟨v,hv,hBase.symm⟩⟩

#print axioms actualWeightedResidual_isometry
#print axioms actualWeightedResidualBall_exists
#print axioms actualWeightedResidualBall_saturation
#print axioms actualWeightedResidualBall_translate_inter_iff

end CannasHarness.Chapter24ActualWeightedResidualBall
