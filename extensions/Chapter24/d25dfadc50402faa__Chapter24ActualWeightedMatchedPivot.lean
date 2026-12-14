import CannasHarness.Chapter24ActualWeightedCrossPivotStabilizerGerm
import CannasHarness.Chapter24ActualWeightedPivotOpenInverse
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! Cannas da Silva §24.5, printed pp. 150–151. The same actual forward
and corrected inverse admit genuine matched open representative sets
in the two selected stabilizer balls. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

noncomputable section
open Set Filter Function Topology
open scoped ContDiff

namespace CannasHarness.Chapter24ActualWeightedMatchedPivot

open Chapter24WeightedFiniteCoordinateChart Chapter24ActualWeightedPivotTransitions
  Chapter24ActualWeightedResidualBall Chapter24ActualWeightedCrossPivotStabilizer
  Chapter24ActualWeightedPivotInverse Chapter24ActualWeightedPivotOpenInverse

variable {n : ℕ}

/-- Actual matched open sets for the exact two maps. The underlying
sets are genuine open sets of the two original affine models. -/
structure ActualWeightedMatchedPivot (w : Fin n → ℕ) (i j : Fin n)
    (hj : 0 < w j) (v : Transverse i) (hv : (sliceVector i v).val j ≠ 0)
    (r s : ℝ) where
  map : OpenPartialHomeomorph (Transverse i) (Transverse j)
  source_center : v ∈ map.source
  target_center : actualWeightedPivotForward w i j v v ∈ map.target
  forward_eq : (map : Transverse i → Transverse j) = actualWeightedPivotForward w i j v
  reverse_eq : (map.symm : Transverse j → Transverse i) = actualWeightedPivotReverse w i j v
  source_ball : map.source ⊆ Metric.ball v r
  target_ball : map.target ⊆ Metric.ball (actualWeightedPivotForward w i j v v) s
  source_overlap : map.source ⊆ {x | (sliceVector i x).val j ≠ 0}
  target_overlap : map.target ⊆ {y | (sliceVector j y).val i ≠ 0}
  invariant_source : ∀ g : actualWeightedAffineStabilizer w i v,
    MapsTo (residualScale w i g.val) map.source map.source
  invariant_target : ∀ h : actualWeightedAffineStabilizer w j (actualWeightedPivotForward w i j v v),
    MapsTo (residualScale w j h.val) map.target map.target
  equivariant_forward : ∀ (g : actualWeightedAffineStabilizer w i v) (x : Transverse i),
    map (residualScale w i g.val x) =
      residualScale w j (actualWeightedCrossPivotStabilizerEquiv w i j hj v hv g).val (map x)
  equivariant_reverse : ∀ (h : actualWeightedAffineStabilizer w j (actualWeightedPivotForward w i j v v))
    (y : Transverse j), y ∈ map.target →
    map.symm (residualScale w j h.val y) =
      residualScale w i ((actualWeightedCrossPivotStabilizerEquiv w i j hj v hv).symm h).val (map.symm y)
  forward_c1 : ContDiffOn ℂ 1 (actualWeightedPivotForward w i j v) map.source
  reverse_c1 : ContDiffOn ℂ 1 (actualWeightedPivotReverse w i j v) map.target

theorem actualWeightedMatchedPivot_exists (w : Fin n → ℕ) (i j : Fin n)
    (hji : j ≠ i) (hi : 0 < w i) (hj : 0 < w j)
    (v : Transverse i) (hv : (sliceVector i v).val j ≠ 0)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    Nonempty (ActualWeightedMatchedPivot w i j hj v hv r s) := by
  obtain ⟨e,hev,heu,heF,heG,heO₁,heO₂,heC₁,heC₂⟩ :=
    actualWeightedPivot_openPartialHomeomorph w i j hji hi hj v hv
  let H := actualWeightedAffineStabilizer w i v
  let F := actualWeightedPivotForward w i j v
  let E := actualWeightedCrossPivotStabilizerEquiv w i j hj v hv
  let u := F v
  letI : Finite (Residual w i) := residual_finite w i hi
  letI : Finite H := Finite.of_injective (fun g : H => g.val) Subtype.val_injective
  let U₀ := (e.source ∩ e ⁻¹' Metric.ball u s) ∩ Metric.ball v r
  have hU₀ : IsOpen U₀ := (e.isOpen_inter_preimage Metric.isOpen_ball).inter Metric.isOpen_ball
  have huv : e v = u := congrFun heF v
  have hv₀ : v ∈ U₀ := ⟨⟨hev,by
    change e v ∈ Metric.ball u s
    rw [huv]
    exact Metric.mem_ball_self hs⟩,Metric.mem_ball_self hr⟩
  let U : Set (Transverse i) := ⋂ g : H, residualScale w i g.val ⁻¹' U₀
  have hU : IsOpen U := isOpen_iInter_of_finite fun g =>
    hU₀.preimage (actualWeightedResidual_isometry w i hi g.val).continuous
  have hvU : v ∈ U := by
    refine mem_iInter.mpr fun g => ?_
    change residualScale w i g.val v ∈ U₀
    rw [(actualWeightedAffineStabilizer_mem w i v g.val).1 g.property]
    exact hv₀
  have hSub : U ⊆ U₀ := by
    intro x hx
    have he : residualScale w i (1 : Residual w i) x ∈ U₀ := mem_iInter.mp hx (1 : H)
    have heq : residualScale w i (1 : Residual w i) x = x := (residualAction w i).one_smul x
    rwa [heq] at he
  have hInvU : ∀ g : H, MapsTo (residualScale w i g.val) U U := by
    intro g x hx
    refine mem_iInter.mpr fun h => ?_
    change residualScale w i h.val (residualScale w i g.val x) ∈ U₀
    have hxg : residualScale w i (h.val*g.val) x ∈ U₀ := mem_iInter.mp hx (h*g)
    have he : residualScale w i (h.val*g.val) x =
        residualScale w i h.val (residualScale w i g.val x) := (residualAction w i).mul_smul h.val g.val x
    rwa [he] at hxg
  let e' := e.restrOpen U hU
  have hSrc : e'.source = U := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.mpr (fun x hx => (hSub hx).1.1)
  have hSrcSub : e'.source ⊆ e.source := by
    rw [hSrc]
    exact fun x hx => (hSub hx).1.1
  have hTgtSub : e'.target ⊆ e.target := by
    intro y hy
    have hY : y ∈ e' '' e'.source := by rwa [e'.image_source_eq_target]
    obtain ⟨x,hx,rfl⟩ := hY
    exact e.map_source (hSrcSub hx)
  have he'F : (e' : Transverse i → Transverse j) = F := heF
  have he'G : (e'.symm : Transverse j → Transverse i) = actualWeightedPivotReverse w i j v := heG
  have hv' : v ∈ e'.source := hSrc.symm ▸ hvU
  have hu' : u ∈ e'.target := by
    have hh := e'.map_source hv'
    rwa [he'F] at hh
  have hb₁ : e'.source ⊆ Metric.ball v r := by
    rw [hSrc]
    exact fun x hx => (hSub hx).2
  have hb₂ : e'.target ⊆ Metric.ball u s := by
    intro y hy
    have hY : y ∈ e' '' e'.source := by rwa [e'.image_source_eq_target]
    obtain ⟨x,hx,rfl⟩ := hY
    exact (hSub (hSrc ▸ hx)).1.2
  have hI₁ : ∀ g : H, MapsTo (residualScale w i g.val) e'.source e'.source := by
    rw [hSrc]
    exact hInvU
  have hCov (g : H) (x : Transverse i) :
      e' (residualScale w i g.val x) = residualScale w j (E g).val (e' x) := by
    rw [he'F]
    exact actualWeightedCrossPivot_stabilizer_equivariant w i j hj v hv g x
  have hT (h : actualWeightedAffineStabilizer w j u) (y : Transverse j) (hy : y ∈ e'.target) :
      let g := E.symm h
      residualScale w j h.val y ∈ e'.target ∧
      e'.symm (residualScale w j h.val y) = residualScale w i g.val (e'.symm y) := by
    let g := E.symm h
    let x := e'.symm y
    have hx : x ∈ e'.source := e'.map_target hy
    have hgx : residualScale w i g.val x ∈ e'.source := hI₁ g hx
    have heq : e' (residualScale w i g.val x) = residualScale w j h.val y := by
      rw [hCov g x,E.apply_symm_apply h,e'.right_inv hy]
    refine ⟨heq ▸ e'.map_source hgx,?_⟩
    rw [← heq,e'.left_inv hgx]
  exact ⟨{ map := e'
           source_center := hv'
           target_center := hu'
           forward_eq := he'F
           reverse_eq := he'G
           source_ball := hb₁
           target_ball := hb₂
           source_overlap := hSrcSub.trans heO₁
           target_overlap := hTgtSub.trans heO₂
           invariant_source := hI₁
           invariant_target := fun h y hy => (hT h y hy).1
           equivariant_forward := hCov
           equivariant_reverse := fun h y hy => (hT h y hy).2
           forward_c1 := heC₁.mono hSrcSub
           reverse_c1 := heC₂.mono hTgtSub }⟩

#print axioms actualWeightedMatchedPivot_exists

end CannasHarness.Chapter24ActualWeightedMatchedPivot
