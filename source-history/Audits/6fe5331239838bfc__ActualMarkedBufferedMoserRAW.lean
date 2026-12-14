import CannasHarness.Chapter30MarkedUniformInverseEstimate
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000

noncomputable section
namespace Cannas.ActualCoisotropicAffine.RawBufferedMoser
open Set Filter CannasHarness.Smooth.Ch11ActualRadialMesh
open scoped ContDiff Topology

private abbrev P := ℝ × ℝ
private abbrev Two := P [⋀^Fin 2]→L[ℝ] ℝ
private abbrev Cov := P →L[ℝ] ℝ
private def dx : Cov := ContinuousLinearMap.fst ℝ ℝ ℝ
private def dy : Cov := ContinuousLinearMap.snd ℝ ℝ ℝ
private def area : Two := markedExteriorOne (fun p : P => p.1 • dy) 0

private theorem area_slots (u v : P) : area ![u,v] = u.1*v.2-v.1*u.2 := by
  have hD : HasFDerivAt (fun p : P => p.1 • dy) (dx.smulRight dy) (0:P) :=
    dx.hasFDerivAt.smul_const dy
  rw [area,markedExteriorOne_on_slots hD,markedOneDerivativePair_apply]
  rfl

private theorem area_leftND : markedTwoLeftNondegenerate area := by
  intro u hu
  have hx := hu (0,1)
  have hy := hu (1,0)
  rw [area_slots] at hx hy
  apply Prod.ext
  · change u.1 = 0
    linarith
  · change u.2 = 0
    linarith

private theorem area_closed (p : P) : markedExteriorTwo (fun _ : P => area) p = 0 := by
  rw [markedExteriorTwo,fderiv_const_apply]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ P ℝ)

private def B₀ : P → Two := fun _ => area
private def B₁ : P → Two := fun p => (1+p.2^2) • area
private def comparison : OpenPartialHomeomorph P P := OpenPartialHomeomorph.refl P
private def A : ℝ → P ≃L[ℝ] P := fun _ => ContinuousLinearEquiv.refl ℝ P
private def δ : P → Two := markedTwoDifference comparison B₀ B₁
private def α : P → Cov := markedRadialPrimitive δ

private theorem B₁_smooth : ContDiff ℝ ∞ B₁ :=
  (contDiff_const.add (contDiff_snd.pow 2)).smul contDiff_const

private theorem B₁_closed (p : P) : markedExteriorTwo B₁ p = 0 := by
  have hd : HasFDerivAt B₁ (((2*p.2) • dy).smulRight area) p := by
    have hDy : HasFDerivAt (fun q : P => q.2) dy p := dy.hasFDerivAt
    have hc : HasFDerivAt (fun q : P => 1+q.2^2) ((2*p.2) • dy) p := by
      simpa only [Nat.reduceSub,pow_one,two_nsmul,two_mul] using (hDy.pow 2).const_add 1
    exact hc.smul_const area
  apply ContinuousAlternatingMap.ext
  intro w
  have hw : (![w 0,w 1,w 2] : Fin 3 → P) = w := by
    funext i
    fin_cases i <;> rfl
  rw [← hw,markedExteriorTwo_on_slots₃,hd.fderiv]
  change ((((2*p.2)* (w 0).2) • area) ![w 1,w 2]) -
    ((((2*p.2)*(w 1).2) • area) ![w 0,w 2]) +
    ((((2*p.2)*(w 2).2) • area) ![w 0,w 1]) = (0:ℝ)
  simp only [ContinuousAlternatingMap.smul_apply,smul_eq_mul,area_slots]
  ring

private theorem comparison_actual : (comparison : P → P) = markedAffineJet A := by
  funext p
  change p = (p.1,0) + (0,p.2)
  apply Prod.ext
  · change p.1 = p.1 + 0
    rw [add_zero]
  · change p.2 = 0 + p.2
    rw [zero_add]

private theorem δ_eq : δ = fun p : P => p.2^2 • area := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro a
  have hid : fderiv ℝ comparison p = ContinuousLinearMap.id ℝ P := fderiv_id
  change B₁ (comparison p) (fderiv ℝ comparison p ∘ a) - B₀ p a = (p.2^2) * area a
  rw [hid]
  change (1+p.2^2) * area a - area a = p.2^2 * area a
  ring

private abbrev G := Equiv.Perm (Fin 2)
local instance : TopologicalSpace G := ⊥
local instance : DiscreteTopology G := ⟨rfl⟩

private def sg : G →* ℝ ≃L[ℝ] ℝ :=
  (ContinuousLinearEquiv.smulLeft (G := ℝˣ) (R₁ := ℝ) (M₁ := ℝ)).comp
    ((Units.map (Int.castRingHom ℝ).toMonoidHom).comp Equiv.Perm.sign)

private theorem sgApply (g : G) (x : ℝ) :
    sg g x = ((↑(Equiv.Perm.sign g) : ℤ) : ℝ) * x := rfl

private theorem sgSwap (x : ℝ) : sg (Equiv.swap (0 : Fin 2) 1) x = -x := by
  rw [sgApply,Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp

private theorem sgCont : Continuous (fun q : G × ℝ => sg q.1 q.2) :=
  continuous_prod_of_discrete_left.mpr (fun g => (sg g).continuous)

private theorem B₀_inv (g : G) (p u v : P) :
    B₀ (splitLinearRepresentation sg sg g p)
      ![splitLinearRepresentation sg sg g u,splitLinearRepresentation sg sg g v] =
      B₀ p ![u,v] := by
  simp only [B₀,area_slots,splitLinearRepresentation_apply,sgApply]
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [h]

private theorem B₁_inv (g : G) (p u v : P) :
    B₁ (splitLinearRepresentation sg sg g p)
      ![splitLinearRepresentation sg sg g u,splitLinearRepresentation sg sg g v] =
      B₁ p ![u,v] := by
  simp only [B₁,ContinuousAlternatingMap.smul_apply,smul_eq_mul,area_slots,
    splitLinearRepresentation_apply,sgApply]
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [h]

private theorem data_ : MarkedActualMoserPencilData sg sg comparison.source B₀ δ α := by
  have hm (x : ℝ) (_ : (x,(0:ℝ)) ∈ comparison.source) :
      ContDiffAt ℝ ∞ (fun y => (A y : P →L[ℝ] P)) x ∧ (∀ t : ℝ, A x (t,0) = (t,0)) ∧
        (B₁ (x,0)).compContinuousLinearMap (A x : P →L[ℝ] P) = B₀ (x,0) := by
    refine ⟨?_,fun _ => rfl,?_⟩
    · change ContDiffAt ℝ ∞ (fun _ : ℝ => ContinuousLinearMap.id ℝ P) x
      exact contDiffAt_const
    · have hB : B₁ (x,0) = area := by simp [B₁]
      rw [hB]
      rfl
  exact actual_affine_window_smooth_relative_moser_pencil sg sg sg A comparison comparison_actual
    contDiff_id.contDiffOn (fun g => mapsTo_univ _ _) (fun _ _ _ => rfl)
    B₀ B₁ contDiffOn_const B₁_smooth.contDiffOn (fun p _ => area_closed p) (fun p _ => B₁_closed p)
    (fun g p _ => B₀_inv g p) (fun g p _ => B₁_inv g p) hm (fun _ _ => area_leftND)

local notation "D" => (markedPencilLocus B₀ δ (markedRadialCore comparison.source))
local notation "V" => (markedCompactClockCore D (Icc (-1:ℝ) 2))
private def p : P := (0,1/2)

private theorem pencil_formula (q : P) (t : ℝ) :
    markedAffinePencil B₀ δ (q,t) = (1+t*q.2^2) • area := by
  rw [markedAffinePencil,δ_eq]
  change area + t • (q.2^2 • area) = (1+t*q.2^2) • area
  rw [smul_smul,add_smul,one_smul]

private theorem p_mem : p ∈ V := by
  intro t ht
  refine ⟨⟨fun s _ => show markedRadial (p,s) ∈ comparison.source from mem_univ _,mem_univ _⟩,?_⟩
  change (markedTwoContract (markedAffinePencil B₀ δ (p,t))).IsInvertible
  apply (markedTwoLeftNondegenerate_iff _).1
  intro u hu
  apply area_leftND u
  intro v
  have h := hu v
  rw [pencil_formula,ContinuousAlternatingMap.smul_apply,smul_eq_mul] at h
  have hc : (1+t*p.2^2) ≠ 0 := by
    change (1+t*(1/2:ℝ)^2) ≠ 0
    have : -1 ≤ t := ht.1
    linarith
  exact (mul_eq_zero.mp h).resolve_left hc

-- Simultaneous buffering is a real restriction, not a copied open
-- set: t=-1 is singular at height one, but height 1/2 fits all times.
example : p ∈ V ∧ ((0,1) : P) ∉ V := by
  refine ⟨p_mem,?_⟩
  intro h
  have h' := (h (-1) (by norm_num : (-1:ℝ) ∈ Icc (-1:ℝ) 2)).2
  have hB : markedAffinePencil B₀ δ (((0,1):P),-1) = 0 := by
    rw [pencil_formula]
    norm_num
  change (markedTwoContract (markedAffinePencil B₀ δ (((0,1):P),-1))).IsInvertible at h'
  rw [hB,map_zero] at h'
  have hu := h'.injective (show (0:P →L[ℝ] Cov) (1,0) = (0:P →L[ℝ] Cov) (0,0) from rfl)
  have hh := congrArg Prod.fst hu
  norm_num at hh

-- Both original forms are supplied, but no equation for δ, α, the
-- solved field, an inverse, a marked jet, or a common set is supplied.
example (x t : ℝ) :
    (x,(0:ℝ)) ∈ V ∧ markedRelativeMoserVector B₀ δ α ((x,0),t) = 0 ∧
      HasFDerivAt (markedRelativeMoserVector B₀ δ α) (0 : (P × ℝ) →L[ℝ] P) ((x,0),t) :=
  ⟨(data_.commonMark x).2 (mem_univ _),data_.markJet x t (mem_univ _)⟩

-- True nontrivial finite action away from the mark.
example :
    markedRelativeMoserVector B₀ δ α (((0,-1/2):P),(1:ℝ)) =
      -markedRelativeMoserVector B₀ δ α (p,1) := by
  have h := data_.fieldCovariance (Equiv.swap (0 : Fin 2) 1) p 1
    (data_.commonClock ⟨p_mem,by norm_num⟩)
  have hact (q : P) : splitLinearRepresentation sg sg (Equiv.swap (0:Fin 2) 1) q = -q := by
    rw [splitLinearRepresentation_apply,sgSwap,sgSwap]
    rfl
  have hp' : -p = ((0,-1/2):P) := by
    change (-(0:ℝ),-(1/2:ℝ)) = _
    norm_num
  simpa only [hact,hp'] using h

-- One actual invariant open chart and bound, not a family of bounds
-- depending on the clock or the input covector.
example :
    ∃ (W : Set P) (C : ℝ), IsOpen W ∧ (0:P) ∈ W ∧ 0 < C ∧ W ⊆ V ∧
      (∀ g : G, MapsTo (splitLinearRepresentation sg sg g) W W) ∧
      ∀ q ∈ W, ∀ t ∈ Icc (-1:ℝ) 2, ∀ v : Cov, ‖markedPencilInverse B₀ δ (q,t) v‖ ≤ C*‖v‖ := by
  obtain ⟨W,C,hW,hp,hC,hWV,hWi,_,hb⟩ :=
    exists_marked_fixed_center_uniform_inverse_bound sg sg sgCont sgCont data_
      (x := 0) (mem_univ _) (fun g => map_zero (sg g))
  exact ⟨W,C,hW,hp,hC,hWV,hWi,hb⟩

private theorem alpha_dx : α p (1,0) = -(1/24:ℝ) := by
  let v : P := (1,0)
  let F := markedRadialIntegrand δ
  let I := Icc (0:ℝ) 1
  let C : Cov →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hδ : ContDiffOn ℝ ∞ δ (univ : Set P) := by
    rw [δ_eq]
    exact ((contDiff_snd.pow 2).smul contDiff_const).contDiffOn
  have hs : ({p}:Set P) ×ˢ I ⊆ markedRadialStrip (univ : Set P) := fun _ _ => mem_univ _
  have ht := local_mesh_pointwise (markedRadialIntegrand_smooth hδ).continuousOn hs
  have hh : Tendsto (fun n : ℕ => C (meshAverage (fun t => F (p,t)) (n+1))) atTop
      (𝓝 (α p v)) := (C.continuous.tendsto (jointMeshLimit F p)).comp ht
  have hEq (n : ℕ) : C (meshAverage (fun t => F (p,t)) (n+1)) =
      meshAverage (fun t : ℝ => -(t^2/8)) (n+1) := by
    simp only [meshAverage,map_smul,map_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    let t := meshPoint (n+1) i
    change markedRadialIntegrand δ (p,t) v = _
    rw [markedRadialIntegrand_apply,δ_eq,ContinuousAlternatingMap.smul_apply,smul_eq_mul,area_slots]
    simp only [markedRadial,markedVertical_apply,markedRadialLinear_apply,p,v,smul_eq_mul]
    change (t*(1/2:ℝ))^2 * (0*(t*0)-1*(1/2)) = -(t^2/8)
    ring
  simp only [hEq] at hh
  have hf (q : P) (_ : q ∈ ({p}:Set P)) (t : ℝ) (_ : t ∈ I) :
      HasDerivAt (fun s : ℝ => -(s^3/24)) (-(t^2/8)) t := by
    have hP : HasDerivAt (fun s : ℝ => s^3) (3*t^2) t := by
      simpa using (hasDerivAt_id t).fun_pow 3
    have ho := (hP.div_const (24:ℝ)).neg
    have hv : -(3*t^2/24) = -(t^2/8) := by ring
    rwa [hv] at ho
  have hc : ContinuousOn (fun z : P × ℝ => -(z.2^2/8)) (({p}:Set P) ×ˢ I) :=
    ((continuous_snd.pow 2).div_const 8).neg.continuousOn
  have he := (actual_equal_mesh_uniform_on_compact_parameters (isCompact_singleton (x := p))
    (F := fun z => -(z.2^3/24)) hc hf).tendsto_at (Set.mem_singleton p)
  have h := tendsto_nhds_unique hh he
  change α p v = -((1:ℝ)^3/24) - (-((0:ℝ)^3/24)) at h
  norm_num at h
  exact h

-- Nonzero vector component, checking the true negative-contraction
-- sign against the evaluated negative radial primitive.
example : (markedRelativeMoserVector B₀ δ α (p,1)).2 = -(1/30:ℝ) := by
  have h := data_.fieldEquation p 1 (data_.commonClock ⟨p_mem,by norm_num⟩) (1,0)
  rw [pencil_formula,ContinuousAlternatingMap.smul_apply,smul_eq_mul,area_slots,alpha_dx] at h
  let w := markedRelativeMoserVector B₀ δ α (p,1)
  change (1+1*(1/2:ℝ)^2) * (w.1*0-1*w.2) = -(-(1/24:ℝ)) at h
  change w.2 = -(1/30:ℝ)
  linarith

#print axioms markedTwoLeftNondegenerate_iff
#print axioms markedAffinePencil_one_pullback
#print axioms markedAffinePencil_timeDerivative
#print axioms markedAffinePencil_exterior
#print axioms markedPencilLocus_isOpen
#print axioms markedCompactClockCore_isOpen
#print axioms markedPencilLocus_invariant
#print axioms markedAffineUniformBufferedPencil
#print axioms markedPencilInverse_smoothOn
#print axioms markedRelativeMoserVector_smoothOn
#print axioms markedRelativeMoserVector_contraction
#print axioms markedRelativeMoserVector_unique
#print axioms markedRelativeMoserVector_jointZeroDerivative
#print axioms markedRelativeMoserVector_equivariant
#print axioms actual_affine_window_smooth_relative_moser_pencil
#print axioms exists_marked_fixed_center_uniform_inverse_bound

end Cannas.ActualCoisotropicAffine.RawBufferedMoser
