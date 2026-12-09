import CannasHarness.CodexAIGCSelectedStatements
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime

/-!
# Global smooth flow from uniform local real-time solutions

For a native real smooth manifold, an actual jointly smooth local
solution family on a common time strip produces a jointly smooth
global group of actual diffeomorphisms by complete curve uniqueness.
This is a true globalization step, not the source of the uniform
local solutions. It applies to the autonomous suspension of a
time-dependent field when such a family has been constructed.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Function Topology
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch06UniformSmoothFlow

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,E))
local notation "IS" => (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,ℝ))

/-- Uniform radius, actual smooth local joint map, and true integral
curves, with no global inverse or composition laws supplied. -/
structure UniformLocalFlow (V : (x : M) → TangentSpace IE x) where
  radius : ℝ
  positive : 0 < radius
  timeMap : ℝ × M → M
  smooth : ContMDiffOn IT IE ∞ timeMap (Ioo (-radius) radius ×ˢ (univ : Set M))
  initial : ∀ x : M, timeMap (0,x) = x
  equation : ∀ x : M, IsMIntegralCurveOn (I := IE) (fun t ↦ timeMap (t,x))
    V (Ioo (-radius) radius)

variable [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- The global smooth autonomous isotopy has the exact ODE everywhere,
the group law, and agrees with the original local family on its
actual time strip. The negative-time map is its true inverse. -/
theorem globalSmoothFlow_of_uniformLocal
    (V : (x : M) → TangentSpace IE x)
    (hV : ContMDiff IE 𝓘(ℝ,E).tangent 1 (fun x ↦ (⟨x,V x⟩ : TangentBundle IE M)))
    (L : UniformLocalFlow V) :
    ∃ ρ : Isotopy E M,
      (∀ x : M, IsMIntegralCurve (I := IE) (fun t ↦ ρ.atTime t x) V) ∧
      (∀ s t : ℝ, ∀ x : M, ρ.atTime (s+t) x = ρ.atTime s (ρ.atTime t x)) ∧
      (∀ t ∈ Ioo (-L.radius) L.radius, ∀ x : M, ρ.atTime t x = L.timeMap (t,x)) := by
  classical
  choose γ hγ₀ hγ using
    exists_isMIntegralCurve_of_isMIntegralCurveOn hV L.positive
      (fun x ↦ ⟨fun t ↦ L.timeMap (t,x),L.initial x,L.equation x⟩)
  let U := Ioo (-L.radius) L.radius
  have hU : IsOpen U := isOpen_Ioo
  have h0 : (0 : ℝ) ∈ U := ⟨neg_lt_zero.mpr L.positive,L.positive⟩
  let F : ℝ → M → M := fun t x ↦ γ x t
  have hF₀ (x : M) : F 0 x = x := hγ₀ x
  have hAdd (s t : ℝ) (x : M) : F (s+t) x = F s (F t x) := by
    have h := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hV
      ((hγ x).comp_add t) (hγ (F t x)) (by
        change γ x (0+t) = γ (F t x) 0
        simp only [zero_add,hγ₀,F])
    exact congrFun h s
  have hLocal (t : ℝ) (ht : t ∈ U) (x : M) : F t x = L.timeMap (t,x) := by
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0 hV
      ((hγ x).isMIntegralCurveOn U) (L.equation x) ((hF₀ x).trans (L.initial x).symm) ht
  have hIter (u : ℝ) (n : ℕ) (x : M) : F ((n : ℝ) * u) x = (F u)^[n] x := by
    induction n with
    | zero => simpa only [Nat.cast_zero,zero_mul,Function.iterate_zero,id_eq] using hF₀ x
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm ((n : ℝ) * u) u,hAdd,
        Function.iterate_succ_apply',ih]
  have hSliceLocal (u : ℝ) (hu : u ∈ U) : ContMDiff IE IE ∞ (F u) := by
    intro x
    have hm : (u,x) ∈ U ×ˢ (univ : Set M) := ⟨hu,mem_univ x⟩
    have hL : ContMDiffAt IT IE ∞ L.timeMap (u,x) :=
      L.smooth.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hm)
    have hJ : ContMDiffAt IE IT ∞ (fun y : M ↦ (u,y)) x :=
      contMDiffAt_const.prodMk contMDiffAt_id
    exact (hL.comp x hJ).congr_of_eventuallyEq (Eventually.of_forall (hLocal u hu))
  have hSlice (t : ℝ) : ContMDiff IE IE ∞ (F t) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (max (1 : ℝ) (|t| / L.radius))
    have hnP : 0 < (n : ℝ) := zero_lt_one.trans ((le_max_left _ _).trans_lt hn)
    let u := t / (n : ℝ)
    have hu : u ∈ U := by
      change -L.radius < u ∧ u < L.radius
      apply abs_lt.mp
      change |t / (n : ℝ)| < L.radius
      rw [abs_div,abs_of_pos hnP]
      have h := (div_lt_iff₀ L.positive).mp ((le_max_right _ _).trans_lt hn)
      exact (div_lt_iff₀ hnP).mpr (by simpa only [mul_comm] using h)
    have he : (n : ℝ) * u = t := by
      dsimp only [u]
      field_simp [hnP.ne']
    have hF : F t = (F u)^[n] := by
      funext x
      rw [← he,hIter]
    rw [hF]
    exact (hSliceLocal u hu).iterate n
  have hJoint : ContMDiff IT IE ∞ (fun z : ℝ × M ↦ F z.1 z.2) := by
    rintro ⟨t,x⟩
    have hm : ((0 : ℝ),F t x) ∈ U ×ˢ (univ : Set M) := ⟨h0,mem_univ (F t x)⟩
    have hL : ContMDiffAt IT IE ∞ L.timeMap (0,F t x) :=
      L.smooth.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hm)
    let J : ℝ × M → ℝ × M := fun z ↦ (z.1-t,F t z.2)
    have ht : ContMDiffAt IT 𝓘(ℝ,ℝ) ∞ (fun z : ℝ × M ↦ z.1-t) (t,x) :=
      ((contDiff_id.sub contDiff_const : ContDiff ℝ ∞ (fun s : ℝ ↦ s-t)).contMDiff.contMDiffAt).comp
        (t,x) contMDiffAt_fst
    have hM : ContMDiffAt IT IE ∞ (fun z : ℝ × M ↦ F t z.2) (t,x) :=
      (hSlice t).contMDiffAt.comp (t,x) contMDiffAt_snd
    have hJ : ContMDiffAt IT IT ∞ J (t,x) := ht.prodMk hM
    have hAt : J (t,x) = (0,F t x) := by simp [J]
    refine (hL.comp_of_eq hJ hAt).congr_of_eventuallyEq ?_
    have hNear : ∀ᶠ z : ℝ × M in 𝓝 (t,x), z.1-t ∈ U :=
      ht.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa only [sub_self] using h0))
    filter_upwards [hNear] with z hz
    exact (congrArg (fun u : ℝ ↦ F u z.2) (sub_add_cancel z.1 t).symm).trans
      ((hAdd (z.1-t) t z.2).trans (hLocal (z.1-t) hz (F t z.2)))
  let φ (t : ℝ) : M ≃ₘ⟮IE,IE⟯ M :=
    { toEquiv :=
        { toFun := F t
          invFun := F (-t)
          left_inv := fun x ↦ by rw [← hAdd,neg_add_cancel,hF₀]
          right_inv := fun x ↦ by rw [← hAdd,add_neg_cancel,hF₀] }
      contMDiff_toFun := hSlice t
      contMDiff_invFun := hSlice (-t) }
  let S : M × ℝ → ℝ × M := fun z ↦ (z.2,z.1)
  have hS : ContMDiff IS IT ∞ S := contMDiff_snd.prodMk contMDiff_fst
  let ρ : Isotopy E M := ⟨φ,hF₀,hJoint.comp hS⟩
  exact ⟨ρ,hγ,hAdd,hLocal⟩

end CannasHarness.Smooth.Ch06UniformSmoothFlow
