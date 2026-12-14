import CannasHarness.Chapter30MarkedInvariantRelativePrimitive
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

noncomputable section
namespace Cannas.ActualCoisotropicAffine.RawRadial

open Set Filter CannasHarness.Smooth.Ch11ActualRadialMesh
open scoped ContDiff Topology

abbrev P := ℝ × ℝ
abbrev Cov := P →L[ℝ] ℝ
abbrev Alt := P [⋀^Fin 2]→L[ℝ] ℝ

private def W : Set P := {q | |q.2| < 2} ∪ {q | 3 < |q.2|}

private theorem wOpen : IsOpen W :=
  (isOpen_lt continuous_snd.abs continuous_const).union (isOpen_lt continuous_const continuous_snd.abs)

-- A genuine open set is shrunk: (0,4) belongs to it, while its 3/4-ray exits.
example : ((0,4) : P) ∈ W ∧ ((0,4) : P) ∉ markedRadialCore W := by
  constructor
  · right
    change (3 : ℝ) < |4|
    norm_num
  · intro h
    have hclock : (3/4 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
    have hnot : ¬ ((|(3/4:ℝ)*4| < 2) ∨ (3 < |(3/4:ℝ)*4|)) := by norm_num
    exact hnot (h _ hclock)

private def dx : Cov := ContinuousLinearMap.fst ℝ ℝ ℝ
private def dy : Cov := ContinuousLinearMap.snd ℝ ℝ ℝ

private def area : Alt :=
  markedExteriorOne (fun q : P => q.1 • dy) 0

private theorem area_slots (u v : P) : area ![u,v] = u.1 * v.2 - v.1 * u.2 := by
  have hD : HasFDerivAt (fun q : P => q.1 • dy) (dx.smulRight dy) (0 : P) :=
    dx.hasFDerivAt.smul_const dy
  rw [area,markedExteriorOne_on_slots hD,markedOneDerivativePair_apply]
  rfl

private def B (q : P) : Alt := q.2 • area

private theorem bSmooth : ContDiffOn ℝ ∞ B W :=
  (contDiff_snd.smul (contDiff_const (c := area))).contDiffOn

private theorem bZero (x : ℝ) : B (x,0) = 0 := by simp [B]

private theorem bSlots (q u v : P) :
    B q ![u,v] = q.2 * (u.1 * v.2 - v.1 * u.2) := by
  change q.2 * area ![u,v] = _
  rw [area_slots]

private theorem bClosed (q : P) : markedExteriorTwo B q = 0 := by
  have hD : HasFDerivAt B (dy.smulRight area) q := dy.hasFDerivAt.smul_const area
  ext w
  have h0 : Fin.removeNth (0 : Fin 3) w = ![w 1,w 2] := by
    funext i
    fin_cases i <;> rfl
  have h1 : Fin.removeNth (1 : Fin 3) w = ![w 0,w 2] := by
    funext i
    fin_cases i <;> rfl
  have h2 : Fin.removeNth (2 : Fin 3) w = ![w 0,w 1] := by
    funext i
    fin_cases i <;> rfl
  rw [markedExteriorTwo,hD.fderiv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_three,h0,h1,h2]
  change (1 : ℤ) • ((w 0).2 • area) ![w 1,w 2] +
    (-1 : ℤ) • ((w 1).2 • area) ![w 0,w 2] +
    (1 : ℤ) • ((w 2).2 • area) ![w 0,w 1] = (0 : ℝ)
  simp only [one_zsmul,neg_zsmul,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  rw [area_slots,area_slots,area_slots]
  ring

private theorem pMem : ((1,1) : P) ∈ markedRadialCore W := by
  intro t ht
  left
  change |t * 1| < 2
  rw [mul_one,abs_of_nonneg ht.1]
  linarith only [ht.2]

-- Off the zero section the actual exterior is nonzero.
example : markedExteriorOne (markedRadialPrimitive B) ((1,1) : P) ![(1,0),(0,1)] = 1 := by
  rw [markedRadialPrimitive_exterior wOpen bSmooth (fun q _ => bClosed q) (fun x _ => bZero x) pMem,
    bSlots]
  norm_num

-- The true relative condition is the full ambient derivative at every marked point.
example (x : ℝ) :
    markedRadialPrimitive B (x,0) = 0 ∧
      HasFDerivAt (markedRadialPrimitive B) (0 : P →L[ℝ] Cov) (x,0) := by
  have h : (x,(0:ℝ)) ∈ W := by
    left
    change |(0:ℝ)| < 2
    norm_num
  exact ⟨markedRadialPrimitive_zero B x,
    markedRadialPrimitive_hasFDerivAt_zero wOpen bSmooth x h (bZero x)⟩

example : ContDiffOn ℝ ∞ (markedRadialPrimitive B) (markedRadialCore W) :=
  markedRadialPrimitive_smoothOn wOpen bSmooth

-- Actual integral value. The sample is -t, not identically zero,
-- and the exact equal-mesh FTC gives the value -1/2.
example : markedRadialPrimitive B ((1,1) : P) ((1,0) : P) = -(1/2 : ℝ) := by
  let p : P := (1,1)
  let v : P := (1,0)
  let F := markedRadialIntegrand B
  let J := Icc (0:ℝ) 1
  let C : Cov →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hC₀ : ({p} : Set P) ×ˢ J ⊆ markedRadialStrip W := by
    intro z hz
    have h := Set.mem_singleton_iff.mp hz.1
    exact markedRadialCore_strip W ⟨by simpa only [h] using pMem, hz.2⟩
  have ht := local_mesh_pointwise (markedRadialIntegrand_smooth bSmooth).continuousOn hC₀
  have hh : Tendsto (fun n : ℕ => C (meshAverage (fun t => F (p,t)) (n+1))) atTop
      (𝓝 (markedRadialPrimitive B p v)) := (C.continuous.tendsto (jointMeshLimit F p)).comp ht
  have hEq (n : ℕ) : C (meshAverage (fun t => F (p,t)) (n+1)) =
      meshAverage (fun t : ℝ => -t) (n+1) := by
    simp only [meshAverage,map_smul,map_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change markedRadialIntegrand B (p,meshPoint (n+1) i) v = _
    rw [markedRadialIntegrand_apply,bSlots]
    simp [p,v,markedRadial]
  have he : (fun n : ℕ => C (meshAverage (fun t => F (p,t)) (n+1))) =
      (fun n : ℕ => meshAverage (fun t : ℝ => -t) (n+1)) := funext hEq
  rw [he] at hh
  have hf (q : P) (_ : q ∈ ({p}:Set P)) (t : ℝ) (_ : t ∈ J) :
      HasDerivAt (fun s : ℝ => -(s^2/2)) (-t) t := by
    have hp : HasDerivAt (fun s : ℝ => s^2) (2*t) t := by
      simpa using (hasDerivAt_id t).fun_pow 2
    have hd := (hp.div_const (2 : ℝ)).neg
    have h : -(2*t/2) = -t := by ring
    rwa [h] at hd
  have hc : ContinuousOn (fun z : P × ℝ => -z.2) (({p}:Set P) ×ˢ J) :=
    continuous_snd.neg.continuousOn
  have hEnd := (actual_equal_mesh_uniform_on_compact_parameters (isCompact_singleton (x := p))
    (F := fun z => -(z.2^2/2)) hc hf).tendsto_at (Set.mem_singleton p)
  have h := tendsto_nhds_unique hh hEnd
  change markedRadialPrimitive B p v = -((1:ℝ)^2/2) - (-((0:ℝ)^2/2)) at h
  norm_num at h
  exact h

private abbrev G := Equiv.Perm (Fin 2)
local instance : TopologicalSpace G := ⊥
local instance : DiscreteTopology G := ⟨rfl⟩
example : CompactSpace G := inferInstance

private def sg : G →* ℝ ≃L[ℝ] ℝ :=
  (ContinuousLinearEquiv.smulLeft (G := ℝˣ) (R₁ := ℝ) (M₁ := ℝ)).comp
    ((Units.map (Int.castRingHom ℝ).toMonoidHom).comp Equiv.Perm.sign)

private theorem sgApply (g : G) (x : ℝ) :
    sg g x = ((↑(Equiv.Perm.sign g) : ℤ) : ℝ) * x := rfl

private theorem sgSwap (x : ℝ) : sg (Equiv.swap (0 : Fin 2) 1) x = -x := by
  rw [sgApply,Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp

private theorem trivialBase (g : G) (x : ℝ) :
    (1 : G →* ℝ ≃L[ℝ] ℝ) g x = x := rfl

private theorem wInv (g : G) :
    MapsTo (splitLinearRepresentation (1 : G →* ℝ ≃L[ℝ] ℝ) sg g) W W := by
  intro q hq
  have h : |sg g q.2| = |q.2| := by
    rw [sgApply]
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg | hg <;> simp [hg]
  change |sg g q.2| < 2 ∨ 3 < |sg g q.2|
  rw [h]
  exact hq

private theorem bInv (g : G) (q u v : P) :
    B (splitLinearRepresentation (1 : G →* ℝ ≃L[ℝ] ℝ) sg g q)
      ![splitLinearRepresentation (1 : G →* ℝ ≃L[ℝ] ℝ) sg g u,
        splitLinearRepresentation (1 : G →* ℝ ≃L[ℝ] ℝ) sg g v] = B q ![u,v] := by
  simp only [bSlots,splitLinearRepresentation_apply,trivialBase,sgApply]
  let a : ℝ := ((↑(Equiv.Perm.sign g) : ℤ) : ℝ)
  have hsq : a*a = 1 := by
    dsimp [a]
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [h]
  change (a*q.2)*(u.1*(a*v.2)-v.1*(a*u.2)) = q.2*(u.1*v.2-v.1*u.2)
  calc
    _ = (a*a)*(q.2*(u.1*v.2-v.1*u.2)) := by ring
    _ = _ := by rw [hsq,one_mul]

-- Compact two-element action is nontrivial on the true normal coordinate.
example :
    markedRadialPrimitive B ((1,-1) : P) ((1,0) : P) = markedRadialPrimitive B ((1,1) : P) (1,0) := by
  have h := markedRadialPrimitive_split_invariant (1 : G →* ℝ ≃L[ℝ] ℝ) sg bSmooth wInv
    (fun g q _ u v => bInv g q u v) (Equiv.swap (0 : Fin 2) 1) pMem ((1,0) : P)
  simpa only [splitLinearRepresentation_apply,trivialBase,sgSwap,neg_zero] using h

#print axioms markedRadialCore_isOpen
#print axioms markedRadialCore_mark_iff
#print axioms markedRadialCore_maps_radial
#print axioms markedRadialCore_split_invariant
#print axioms local_mesh_limit_hasFDerivAt
#print axioms local_mesh_limit_contDiffOn
#print axioms markedRadial_spatial_slot_derivative
#print axioms markedRadial_endpoint_has_signed_time_derivative
#print axioms markedRadialPrimitive_zero
#print axioms markedRadialPrimitive_hasFDerivAt
#print axioms markedRadialPrimitive_smoothOn
#print axioms markedRadialPrimitive_exterior
#print axioms markedRadialPrimitive_hasFDerivAt_zero
#print axioms markedRadialPrimitive_split_invariant

end Cannas.ActualCoisotropicAffine.RawRadial
