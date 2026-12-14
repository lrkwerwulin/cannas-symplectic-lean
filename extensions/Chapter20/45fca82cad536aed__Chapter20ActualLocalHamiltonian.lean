import CannasHarness.Chapter20ActualJointLegendre
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
Cannas da Silva §20.3, PDF131 p.123 b001–b002 and b005, on a literal
open coordinate product. Every regularity and fiber hypothesis is restricted
to the chosen open base. The Hamiltonian below agrees with the printed value
on that product; any total extension outside it is irrelevant.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace CannasHarness.Chapter20ActualLocalHamiltonian

open CannasHarness.Chapter20ActualJointLegendre

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Literal tangent and cotangent coordinate products above the same base open. -/
def tangentProduct (U : Set X) (V : Type*) : Set (X × V) :=
  U ×ˢ univ

def cotangentProduct (U : Set X) (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] : Set (X × Covector V) :=
  U ×ˢ univ

variable (U : Set X) (F : X × V → ℝ)

def FibersBijective : Prop :=
  ∀ x ∈ U, Function.Bijective (fun v : V => momentum F (x,v))

def FibersRegular : Prop :=
  ∀ z : X × V, z.1 ∈ U →
    ∃ B : V ≃L[ℝ] Covector V,
      fderiv ℝ (fun v : V => momentum F (z.1,v)) z.2 = B.toContinuousLinearMap

omit [NormedSpace ℝ X] [NormedSpace ℝ V] in
theorem open_tangentProduct (hU : IsOpen U) : IsOpen (tangentProduct U V) :=
  hU.prod isOpen_univ

omit [NormedSpace ℝ X] in
theorem open_cotangentProduct (hU : IsOpen U) : IsOpen (cotangentProduct U V) :=
  hU.prod isOpen_univ

/-- The actual joint momentum is smooth locally on the chosen open base. -/
theorem momentum_smooth_on
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ F (tangentProduct U V)) :
    ContDiffOn ℝ ∞ (momentum F) (tangentProduct U V) := by
  intro z hz
  let C : ((X × V) →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ V (X × V) ℝ).flip (ContinuousLinearMap.inr ℝ X V)
  have hF := hf.contDiffAt ((open_tangentProduct (V := V) U hU).mem_nhds hz)
  have hC : ContDiffAt ℝ ∞ (fun y => C (fderiv ℝ F y)) z :=
    C.contDiff.contDiffAt.comp z (hF.fderiv_right (m := ∞) (by simp))
  have hEq : momentum F =ᶠ[𝓝 z] (fun y => C (fderiv ℝ F y)) := by
    filter_upwards [(open_tangentProduct (V := V) U hU).mem_nhds hz] with y hy
    exact momentum_eq_total_restriction F y
      ((hf.contDiffAt ((open_tangentProduct (V := V) U hU).mem_nhds hy)).differentiableAt (by simp))
  exact (hC.congr_of_eventuallyEq hEq).contDiffWithinAt

theorem legendre_smooth_on
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ F (tangentProduct U V)) :
    ContDiffOn ℝ ∞ (legendre F) (tangentProduct U V) :=
  contDiffOn_fst.prodMk (momentum_smooth_on U F hU hf)

/-- Recover the actual triangular derivative on the open product. -/
theorem legendre_local_invertible_derivative
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ F (tangentProduct U V))
    (hnd : FibersRegular U F) {z : X × V} (hz : z ∈ tangentProduct U V) :
    ∃ T : (X × V) ≃L[ℝ] (X × Covector V),
      HasFDerivAt (legendre F) T.toContinuousLinearMap z := by
  obtain ⟨B,hB⟩ := hnd z hz.1
  let C := fderiv ℝ (momentum F) z
  have hm : HasFDerivAt (momentum F) C z :=
    (((momentum_smooth_on U F hU hf).contDiffAt
      ((open_tangentProduct (V := V) U hU).mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have h0 : HasFDerivAt (fun _ : V => z.1) (0 : V →L[ℝ] X) z.2 :=
    hasFDerivAt_const z.1 z.2
  have hi : HasFDerivAt (fun v : V => v) (ContinuousLinearMap.id ℝ V) z.2 :=
    hasFDerivAt_id z.2
  have hS : HasFDerivAt (fun v : V => (z.1,v)) (ContinuousLinearMap.inr ℝ X V) z.2 := by
    simpa [ContinuousLinearMap.inr] using h0.prodMk hi
  have hslice : HasFDerivAt (fun v : V => momentum F (z.1,v))
      (C.comp (ContinuousLinearMap.inr ℝ X V)) z.2 := by
    simpa only [Function.comp_def] using hm.comp z.2 hS
  have hblk : C.comp (ContinuousLinearMap.inr ℝ X V) = B.toContinuousLinearMap :=
    hslice.fderiv.symm.trans hB
  exact ⟨triangular C B hblk, (ContinuousLinearMap.fst ℝ X V).hasFDerivAt.prodMk hm⟩

/-- Actual fiber inverse on the chosen base. The default value is never
interpreted as a solution outside the chosen open set. -/
def localInverse (hb : FibersBijective U F) (p : X × Covector V) : X × V := by
  classical
  exact (p.1, if hx : p.1 ∈ U then ((hb p.1 hx).2 p.2).choose else 0)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem localInverse_base (hb : FibersBijective U F) (p : X × Covector V) :
    (localInverse U F hb p).1 = p.1 := rfl

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem localInverse_fiber (hb : FibersBijective U F) {p : X × Covector V} (hp : p.1 ∈ U) :
    momentum F (localInverse U F hb p) = p.2 := by
  classical
  have hI : localInverse U F hb p = (p.1, ((hb p.1 hp).2 p.2).choose) := by
    simp only [localInverse, dif_pos hp]
  rw [hI]
  exact ((hb p.1 hp).2 p.2).choose_spec

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem localInverse_mapsTo (hb : FibersBijective U F) :
    MapsTo (localInverse U F hb) (cotangentProduct U V) (tangentProduct U V) := by
  intro p hp
  exact ⟨hp.1,trivial⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem legendre_mapsTo :
    MapsTo (legendre F) (tangentProduct U V) (cotangentProduct U V) := by
  intro p hp
  exact ⟨hp.1,trivial⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem legendre_local_injective (hb : FibersBijective U F) :
    InjOn (legendre F) (tangentProduct U V) := by
  rintro ⟨x,v⟩ hx ⟨y,w⟩ hy H
  have hxy : x = y := congrArg Prod.fst H
  subst y
  exact congrArg (fun u => (x,u)) ((hb x hx.1).1 (congrArg Prod.snd H))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem legendre_local_right_inv (hb : FibersBijective U F)
    {p : X × Covector V} (hp : p ∈ cotangentProduct U V) :
    legendre F (localInverse U F hb p) = p :=
  Prod.ext (localInverse_base U F hb p) (localInverse_fiber U F hb hp.1)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem legendre_local_left_inv (hb : FibersBijective U F) {z : X × V}
    (hz : z ∈ tangentProduct U V) :
    localInverse U F hb (legendre F z) = z := by
  have hp := legendre_mapsTo U F hz
  exact legendre_local_injective U F hb (localInverse_mapsTo U F hb hp) hz
    (legendre_local_right_inv U F hb hp)

/-- The IFT branch agrees with the chosen inverse only after restricting
its values to the actual old open product by continuity. -/
theorem localInverse_smooth_on [CompleteSpace X] [CompleteSpace V]
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ F (tangentProduct U V))
    (hb : FibersBijective U F) (hnd : FibersRegular U F) :
    ContDiffOn ℝ ∞ (localInverse U F hb) (cotangentProduct U V) := by
  intro p hp
  let z := localInverse U F hb p
  have hz : z ∈ tangentProduct U V := localInverse_mapsTo U F hb hp
  have hpz : legendre F z = p := legendre_local_right_inv U F hb hp
  obtain ⟨T,hT⟩ := legendre_local_invertible_derivative U F hU hf hnd hz
  have hh : ContDiffAt ℝ ∞ (legendre F) z :=
    (legendre_smooth_on U F hU hf).contDiffAt ((open_tangentProduct (V := V) U hU).mem_nhds hz)
  let E := hh.toOpenPartialHomeomorph (legendre F) hT (by simp)
  have hzE : z ∈ E.source := hh.mem_toOpenPartialHomeomorph_source hT (by simp)
  have hpE : p ∈ E.target := hpz ▸ E.map_source hzE
  have hInv : ContDiffAt ℝ ∞ (E.symm : (X × Covector V) → (X × V)) p := by
    rw [← hpz]
    exact hh.to_localInverse hT (by simp)
  have hpInv : E.symm p = z := by
    rw [← hpz]
    exact E.left_inv hzE
  have hStay : ∀ᶠ q in 𝓝 p, E.symm q ∈ tangentProduct U V :=
    hInv.continuousAt.eventually_mem
      ((open_tangentProduct (V := V) U hU).mem_nhds (hpInv.symm ▸ hz))
  have hEq : localInverse U F hb =ᶠ[𝓝 p] (E.symm : (X × Covector V) → (X × V)) := by
    filter_upwards [(open_cotangentProduct (V := V) U hU).mem_nhds hp,
      E.open_target.mem_nhds hpE, hStay] with q hq hqE hqz
    exact legendre_local_injective U F hb (localInverse_mapsTo U F hb hq) hqz
      ((legendre_local_right_inv U F hb hq).trans (E.right_inv hqE).symm)
  exact (hInv.congr_of_eventuallyEq hEq).contDiffWithinAt

/-- Genuine Legendre diffeomorphism between the original open products. -/
def legendrePartial [CompleteSpace X] [CompleteSpace V]
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ F (tangentProduct U V))
    (hb : FibersBijective U F) (hnd : FibersRegular U F) :
    OpenPartialHomeomorph (X × V) (X × Covector V) where
  toPartialEquiv :=
    { toFun := legendre F
      invFun := localInverse U F hb
      source := tangentProduct U V
      target := cotangentProduct U V
      map_source' := legendre_mapsTo U F
      map_target' := localInverse_mapsTo U F hb
      left_inv' := fun _ hz => legendre_local_left_inv U F hb hz
      right_inv' := fun _ hp => legendre_local_right_inv U F hb hp }
  open_source := open_tangentProduct (V := V) U hU
  open_target := open_cotangentProduct (V := V) U hU
  continuousOn_toFun := (legendre_smooth_on U F hU hf).continuousOn
  continuousOn_invFun := (localInverse_smooth_on U F hU hf hb hnd).continuousOn

theorem legendrePartial_reverse_smooth [CompleteSpace X] [CompleteSpace V]
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ F (tangentProduct U V))
    (hb : FibersBijective U F) (hnd : FibersRegular U F) :
    ContDiffOn ℝ ∞
      ((legendrePartial U F hU hf hb hnd).symm : (X × Covector V) → (X × V))
      (cotangentProduct U V) :=
  localInverse_smooth_on U F hU hf hb hnd

def hamiltonianOn (hb : FibersBijective U F) (p : X × Covector V) : ℝ :=
  p.2 (localInverse U F hb p).2 - F (localInverse U F hb p)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- This is the actual printed Legendre value on the same restricted inverse. -/
theorem hamiltonianOn_value (hb : FibersBijective U F) {z : X × V}
    (hz : z ∈ tangentProduct U V) :
    hamiltonianOn U F hb (legendre F z) = momentum F z z.2 - F z := by
  unfold hamiltonianOn
  rw [legendre_local_left_inv U F hb hz]
  rfl

theorem hamiltonianOn_smooth [CompleteSpace X] [CompleteSpace V]
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ F (tangentProduct U V))
    (hb : FibersBijective U F) (hnd : FibersRegular U F) :
    ContDiffOn ℝ ∞ (hamiltonianOn U F hb) (cotangentProduct U V) := by
  intro p hp
  have hpU := (open_cotangentProduct (V := V) U hU).mem_nhds hp
  have hz := localInverse_mapsTo U F hb hp
  have hI := (localInverse_smooth_on U F hU hf hb hnd).contDiffAt hpU
  have hPat : ContDiffAt ℝ ∞ (fun p : X × Covector V => p.2) p := contDiffAt_snd
  have hV : ContDiffAt ℝ ∞ (fun q => (localInverse U F hb q).2) p := by
    change ContDiffAt ℝ ∞ (Prod.snd ∘ localInverse U F hb) p
    exact contDiffAt_snd.comp p hI
  have hFat := hf.contDiffAt ((open_tangentProduct (V := V) U hU).mem_nhds hz)
  have hA : ContDiffAt ℝ ∞ (fun p => F (localInverse U F hb p)) p := by
    change ContDiffAt ℝ ∞ (F ∘ localInverse U F hb) p
    exact hFat.comp p hI
  exact ((hPat.clm_apply hV).sub hA).contDiffWithinAt

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem hamiltonianOn_unique (hb : FibersBijective U F) {K : X × Covector V → ℝ}
    (hK : ∀ z ∈ tangentProduct U V, K (legendre F z) = momentum F z z.2 - F z) :
    EqOn K (hamiltonianOn U F hb) (cotangentProduct U V) := by
  intro p hp
  let z := localInverse U F hb p
  have hz : z ∈ tangentProduct U V := localInverse_mapsTo U F hb hp
  have hL : legendre F z = p := legendre_local_right_inv U F hb hp
  rw [← hL,hK z hz,hamiltonianOn_value U F hb hz]

#print axioms momentum_smooth_on
#print axioms legendre_local_invertible_derivative
#print axioms legendre_local_right_inv
#print axioms localInverse_smooth_on
#print axioms legendrePartial_reverse_smooth
#print axioms hamiltonianOn_value
#print axioms hamiltonianOn_smooth
#print axioms hamiltonianOn_unique

end CannasHarness.Chapter20ActualLocalHamiltonian
