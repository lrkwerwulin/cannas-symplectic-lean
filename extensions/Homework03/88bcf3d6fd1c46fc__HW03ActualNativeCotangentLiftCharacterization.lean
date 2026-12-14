import CannasHarness.HW03ActualNativeCotangentProjectionRightInverse
import CannasHarness.HW03ActualNativeCotangentZeroAndBaseDescent

/-! Cannas Homework 3(3), completion in the original finite-dimensional
real cotangent setting. Intrinsic alpha and the true base projection
identity, differentiated on the actual manifolds, identify the true
covector. This determines the literal cotangent lift and its actual
fiber law for every real scalar, including the negative ones. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1850000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle ContinuousLinearMap TopologicalSpace
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.HW03ActualCotangentEuler

open CannasHarness.Chapter20NativeCotangentExtChartOverlap
open CannasHarness.Smooth.Ch18ActualCotangentLift

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "CR" => NativeCot (E := E) (M := M)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,Fiber E)
local notation "P" => Phase E
local notation "D" => Fiber E
local notation "BF" => (M ≃ₘ⟮IE,IE⟯ M)
local notation "DF" => (CR ≃ₘ⟮IC,IC⟯ CR)

/-- The same book formula for the actual cotangent lift, with the
native base differential of the true inverse at the true image. -/
def nativeEulerActualBaseCotangentLift (f : BF) (z : CR) : CR :=
  ⟨f z.proj,z.snd.comp (mfderiv IE IE f.symm (f z.proj))⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- True inverse differential identity on the actual base. -/
theorem nativeEulerBaseDiffeomorph_derivative_right (f : BF) (x : M)
    (v : TangentSpace IE (f x)) :
    mfderiv IE IE f x (mfderiv IE IE f.symm (f x) v) = v := by
  let y := f x
  have hJ : MDifferentiableAt IE IE f.symm y :=
    (f.symm.contMDiff y).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt IE IE f (f.symm y) :=
    (f.contMDiff (f.symm y)).mdifferentiableAt (by simp)
  have he : (fun q : M => f (f.symm q)) = id := funext f.apply_symm_apply
  have hM : (mfderiv IE IE (f ∘ f.symm) y : E →L[ℝ] E) =
      (mfderiv IE IE f (f.symm y)).comp (mfderiv IE IE f.symm y) := mfderiv_comp y hf hJ
  have hI : (mfderiv IE IE id y : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := mfderiv_id
  have hE : (mfderiv IE IE (f ∘ f.symm) y : E →L[ℝ] E) = mfderiv IE IE id y := mfderiv_congr he
  have hX : (mfderiv IE IE f (f.symm y) : E →L[ℝ] E) = mfderiv IE IE f x :=
    mfderiv_congr_point (f.symm_apply_apply x)
  exact congrArg (fun L : E →L[ℝ] E => L v)
    ((congrArg (fun L : E →L[ℝ] E => L.comp (mfderiv IE IE f.symm y)) hX).symm.trans
      (hM.symm.trans (hE.trans hI)))

/-- Differentiating the actual projection identity gives exactly the
second true differential identity in the author's hint. -/
theorem nativeEulerBaseDown_projection_derivative [FiniteDimensional ℝ E] [T2Space M]
    (G : DF) (hα : NativeEulerPreservesTautological G) (z : CR) :
    (mfderiv IC IE (fun u : CR => u.proj) (G z)).comp (mfderiv IC IC G z) =
      (mfderiv IE IE (nativeEulerBaseDownDiffeomorph G hα) z.proj).comp
        (mfderiv IC IE (fun u : CR => u.proj) z) := by
  let p := fun u : CR => u.proj
  let f := nativeEulerBaseDownDiffeomorph G hα
  have he : p ∘ G = f ∘ p := (nativeEulerBaseDownDiffeomorph_projection G hα).symm
  have hp : ContMDiff IC IE ∞ p :=
    Bundle.contMDiff_proj (fun x : M => CotFiber (E := E) x)
  have h₀ : MDifferentiableAt IC IE p z := (hp z).mdifferentiableAt (by simp)
  have h₁ : MDifferentiableAt IC IE p (G z) := (hp (G z)).mdifferentiableAt (by simp)
  have hG : MDifferentiableAt IC IC G z := (G.contMDiff z).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt IE IE f (p z) := (f.contMDiff (p z)).mdifferentiableAt (by simp)
  have hE : (mfderiv IC IE (p ∘ G) z : P →L[ℝ] E) = mfderiv IC IE (f ∘ p) z :=
    mfderiv_congr he
  exact (mfderiv_comp z h₁ hG).symm.trans (hE.trans (mfderiv_comp z hf h₀))

/-- Preserving native alpha identifies the native cotangent covectors
after composition with the actual derivative of the descended base
map. The projection derivative is genuinely surjective at this
covector, from a native local section through this very point. -/
theorem nativeEulerBaseDown_covector_forward [FiniteDimensional ℝ E] [T2Space M]
    (G : DF) (hα : NativeEulerPreservesTautological G) (z : CR) :
    let eta : D := (G z).snd
    let xi : D := z.snd
    eta.comp (mfderiv IE IE (nativeEulerBaseDownDiffeomorph G hα) z.proj) = xi := by
  let p := fun u : CR => u.proj
  let f := nativeEulerBaseDownDiffeomorph G hα
  let eta : D := (G z).snd
  let xi : D := z.snd
  change eta.comp (mfderiv IE IE f z.proj : E →L[ℝ] E) = xi
  ext v
  obtain ⟨u,hu⟩ := nativeEulerProjection_derivative_surjective z v
  have hD : mfderiv IC IE p (G z) (mfderiv IC IC G z u) =
      mfderiv IE IE f z.proj (mfderiv IC IE p z u) :=
    congrArg (fun L : P →L[ℝ] E => L u) (nativeEulerBaseDown_projection_derivative G hα z)
  have hA : eta (mfderiv IC IE p (G z) (mfderiv IC IC G z u)) = xi (mfderiv IC IE p z u) :=
    congrArg (fun L : P →L[ℝ] ℝ => L u) (hα z)
  rw [hD,hu] at hA
  exact hA

/-- The exact original inverse-derivative formula for the true
covector at the image point. -/
theorem nativeEulerBaseDown_covector_inverse [FiniteDimensional ℝ E] [T2Space M]
    (G : DF) (hα : NativeEulerPreservesTautological G) (z : CR) :
    let eta : D := (G z).snd
    let xi : D := z.snd
    let f := nativeEulerBaseDownDiffeomorph G hα
    eta = xi.comp (mfderiv IE IE f.symm (f z.proj)) := by
  let f := nativeEulerBaseDownDiffeomorph G hα
  let eta : D := (G z).snd
  let xi : D := z.snd
  let J : E →L[ℝ] E := mfderiv IE IE f.symm (f z.proj)
  change eta = xi.comp J
  have hC : eta.comp (mfderiv IE IE f z.proj : E →L[ℝ] E) = xi :=
    nativeEulerBaseDown_covector_forward G hα z
  ext v
  have h := congrArg (fun L : D => L (J v)) hC
  change eta (mfderiv IE IE f z.proj (J v)) = xi (J v) at h
  have hJ : mfderiv IE IE f z.proj (J v) = v :=
    nativeEulerBaseDiffeomorph_derivative_right f z.proj v
  rw [hJ] at h
  exact h

/-- Literal equality with the author's actual cotangent lift of the
genuine descended base diffeomorphism. -/
theorem nativeEulerActualCotangentLift_of_alpha [FiniteDimensional ℝ E] [T2Space M]
    (G : DF) (hα : NativeEulerPreservesTautological G) (z : CR) :
    G z = nativeEulerActualBaseCotangentLift (nativeEulerBaseDownDiffeomorph G hα) z := by
  let f := nativeEulerBaseDownDiffeomorph G hα
  let q : D := z.snd.comp (mfderiv IE IE f.symm (f z.proj))
  let eta : D := (G z).snd
  have hcov : eta = q := nativeEulerBaseDown_covector_inverse G hα z
  have hbase : (G z).proj = f z.proj := (nativeEulerBaseDown_projection G hα z).symm
  calc
    G z = (⟨(G z).proj,q⟩ : CR) :=
      congrArg (fun p : D => (⟨(G z).proj,p⟩ : CR)) hcov
    _ = _ := congrArg (fun x : M => (⟨x,q⟩ : CR)) hbase

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeEulerActualBaseCotangentLift_comp_scale (f : BF) (r : ℝ) (z : CR) :
    nativeEulerActualBaseCotangentLift f (nativeEulerFiberScale r z) =
      nativeEulerFiberScale r (nativeEulerActualBaseCotangentLift f z) := by
  let p : D := z.snd
  let J : E →L[ℝ] E := mfderiv IE IE f.symm (f z.proj)
  have h : (r • p).comp J = r • (p.comp J) := by
    ext u
    rfl
  exact congrArg (fun q : D => (⟨f z.proj,q⟩ : CR)) h

/-- The entire literal real-scalar identity, now including the
negative case because the actual map has already been identified
with its genuine cotangent lift. -/
theorem nativeEulerFiberScale_commutes_all [FiniteDimensional ℝ E] [T2Space M]
    (G : DF) (hα : NativeEulerPreservesTautological G) (r : ℝ) (z : CR) :
    G (nativeEulerFiberScale r z) = nativeEulerFiberScale r (G z) := by
  let f := nativeEulerBaseDownDiffeomorph G hα
  calc
    G (nativeEulerFiberScale r z) =
        nativeEulerActualBaseCotangentLift f (nativeEulerFiberScale r z) :=
      nativeEulerActualCotangentLift_of_alpha G hα (nativeEulerFiberScale r z)
    _ = nativeEulerFiberScale r (nativeEulerActualBaseCotangentLift f z) :=
      nativeEulerActualBaseCotangentLift_comp_scale f r z
    _ = nativeEulerFiberScale r (G z) :=
      congrArg (nativeEulerFiberScale r) (nativeEulerActualCotangentLift_of_alpha G hα z).symm

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeEulerActualBaseCotangentLift_base_unique (f g : BF)
    (h : ∀ z : CR, nativeEulerActualBaseCotangentLift f z = nativeEulerActualBaseCotangentLift g z) :
    f = g := by
  apply DFunLike.ext
  intro x
  exact congrArg (fun z : CR => z.proj) (h (zeroCot (E := E) x))

theorem nativeEulerActualCotangentLift_existsUnique [FiniteDimensional ℝ E] [T2Space M]
    (G : DF) (hα : NativeEulerPreservesTautological G) :
    ∃! f : BF, ∀ z : CR, G z = nativeEulerActualBaseCotangentLift f z := by
  refine ⟨nativeEulerBaseDownDiffeomorph G hα,nativeEulerActualCotangentLift_of_alpha G hα,?_⟩
  intro f hf
  exact nativeEulerActualBaseCotangentLift_base_unique f (nativeEulerBaseDownDiffeomorph G hα)
    (fun z => (hf z).symm.trans (nativeEulerActualCotangentLift_of_alpha G hα z))

#print axioms nativeEulerBaseDiffeomorph_derivative_right
#print axioms nativeEulerBaseDown_projection_derivative
#print axioms nativeEulerBaseDown_covector_forward
#print axioms nativeEulerBaseDown_covector_inverse
#print axioms nativeEulerActualCotangentLift_of_alpha
#print axioms nativeEulerActualBaseCotangentLift_comp_scale
#print axioms nativeEulerFiberScale_commutes_all
#print axioms nativeEulerActualCotangentLift_existsUnique
end CannasHarness.Smooth.HW03ActualCotangentEuler
