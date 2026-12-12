import CannasHarness.Chapter07ActualPencilMoserField
import CannasHarness.Chapter10GrayCoordinateVariationRepair

/-! Narrow rechecked native alternating/bilinear Cartan calculus for
GLOBAL Moser transport. The bounded conversion and cancellation proof are
scoped rederivations of the checked local Chapter28 support; no local-flow
provider is used, no old artifact edited, and no extra original credit.
Actual moving-map variation is derived from its true ODE germ. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch07TwoFormVariation
open Ch10GrayRankOneSolver Ch10GrayNativeContactCoordinates Ch10GrayCoordinateVariationRepair
variable {F E D : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
local notation "Alt2" => E [⋀^Fin 2]→L[ℝ] ℝ

/-- Exact bounded linear conversion of a continuous alternating two-form
into its continuous bilinear pairing. -/
def twoToBilin : (F [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] F →L[ℝ] ℝ) :=
  let R := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := F) (F := ℝ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  ((ContinuousLinearMap.compL ℝ F (F [⋀^Fin 1]→L[ℝ] ℝ) (F →L[ℝ] ℝ)) R).comp
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := F) (F := ℝ) (n := 1)).toContinuousLinearMap

@[simp] theorem twoToBilin_apply (A : F [⋀^Fin 2]→L[ℝ] ℝ) (u v : F) :
    twoToBilin A u v = A ![u,v] := by
  let Q := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := F) (F := ℝ) (0 : Fin 1)
  have H := congrArg (fun B : F [⋀^Fin 1]→L[ℝ] ℝ ↦ B ![v]) (Q.apply_symm_apply (A.curryLeft u))
  exact H

theorem twoToBilin_skew (A : F [⋀^Fin 2]→L[ℝ] ℝ) (u v : F) :
    twoToBilin A u v = -twoToBilin A v u := by
  rw [twoToBilin_apply,twoToBilin_apply]
  have H := A.toAlternatingMap.map_swap (v := ![v,u]) (by decide : (0 : Fin 2) ≠ 1)
  have he : (![v,u] : Fin 2 → F) ∘ Equiv.swap 0 1 = ![u,v] := by
    funext i; fin_cases i <;> rfl
  change A ((![v,u] : Fin 2 → F) ∘ Equiv.swap 0 1) = -A ![v,u] at H
  rwa [he] at H

/-- Differentiation commutes with this actual bounded conversion. -/
theorem twoToBilin_fderiv (A : F → F [⋀^Fin 2]→L[ℝ] ℝ) {x : F}
    (hA : DifferentiableAt ℝ A x) (a b c : F) :
    fderiv ℝ (fun y ↦ twoToBilin (A y)) x a b c = (fderiv ℝ A x a) ![b,c] := by
  letI : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  have ht : HasFDerivAt (twoToBilin (F := F)) (twoToBilin (F := F)) (A x) :=
    (twoToBilin (F := F)).hasFDerivAt
  have H := (HasFDerivAt.comp (𝕜 := ℝ) (E := F) (F := F [⋀^Fin 2]→L[ℝ] ℝ)
    (G := F →L[ℝ] F →L[ℝ] ℝ) x ht hA.hasFDerivAt).fderiv
  exact (congrArg (fun T : F →L[ℝ] (F →L[ℝ] F →L[ℝ] ℝ) ↦ T a b c) H).trans
    (twoToBilin_apply _ b c)

/-- Native exterior closedness gives exactly the cyclic bilinear
derivative equation required by the historical checked integral primitive. -/
theorem twoToBilin_closed_cyclic (A : F → F [⋀^Fin 2]→L[ℝ] ℝ) {x : F}
    (hA : DifferentiableAt ℝ A x) (hc : extDeriv A x = 0) (a b c : F) :
    fderiv ℝ (fun y ↦ twoToBilin (A y)) x a b c +
      fderiv ℝ (fun y ↦ twoToBilin (A y)) x b c a +
      fderiv ℝ (fun y ↦ twoToBilin (A y)) x c a b = 0 := by
  rw [twoToBilin_fderiv A hA,twoToBilin_fderiv A hA,twoToBilin_fderiv A hA]
  have H := congrArg (fun B : F [⋀^Fin 3]→L[ℝ] ℝ ↦ B ![a,b,c]) hc
  change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ A x) ![a,b,c] = 0 at H
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply] at H
  rw [Fin.sum_univ_three] at H
  have h0 : (0 : Fin 3).removeNth (![a,b,c] : Fin 3 → F) = ![b,c] := by ext i; fin_cases i <;> rfl
  have h1 : (1 : Fin 3).removeNth (![a,b,c] : Fin 3 → F) = ![a,c] := by ext i; fin_cases i <;> rfl
  have h2 : (2 : Fin 3).removeNth (![a,b,c] : Fin 3 → F) = ![a,b] := by ext i; fin_cases i <;> rfl
  simp only [h0,h1,h2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Fin.val_zero,Fin.val_one,Fin.val_two,pow_zero,pow_one,pow_two,neg_one_mul,neg_neg,
    one_smul,neg_smul] at H
  change (fderiv ℝ A x a) ![b,c] + -(fderiv ℝ A x b) ![a,c] +
    (fderiv ℝ A x c) ![a,b] = 0 at H
  have hs := twoToBilin_skew (fderiv ℝ A x b) c a
  rw [twoToBilin_apply,twoToBilin_apply] at hs
  linarith

/-- Exact bounded conversion commutes with the joint derivative,
including time and space directions. -/
theorem joint_twoToBilin_fderiv (A : ℝ × E → Alt2) {p : ℝ × E}
    (hA : DifferentiableAt ℝ A p) (v : ℝ × E) :
    fderiv ℝ (fun z ↦ twoToBilin (A z)) p v = twoToBilin (fderiv ℝ A p v) := by
  letI : NormedAddCommGroup ((E →L[ℝ] E →L[ℝ] ℝ)) := ContinuousLinearMap.toNormedAddCommGroup
  have hT : HasFDerivAt (twoToBilin (F := E)) (twoToBilin (F := E)) (A p) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := Alt2) (F := (E →L[ℝ] E →L[ℝ] ℝ)) (twoToBilin (F := E))
  have H := (HasFDerivAt.comp (𝕜 := ℝ) (E := ℝ × E) (F := Alt2) (G := (E →L[ℝ] E →L[ℝ] ℝ))
    p hT hA.hasFDerivAt).fderiv
  exact congrArg (fun L : (ℝ × E) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) ↦ L v) H

/-- Genuine Moser derivative cancellation from native spatial closedness,
the native exterior equation for alpha and the ACTUAL contraction germ.
The two-form is alternating, so no separate derivative-skew premise is
silently included. -/
theorem actual_moser_cancellation
    (A : ℝ × E → Alt2) (α : E → Dual E) (X : ℝ × E → E) (t : ℝ) (y : E)
    (hA : DifferentiableAt ℝ A (t,y)) (hα : DifferentiableAt ℝ α y)
    (hX : DifferentiableAt ℝ X (t,y))
    (hClosed : extDeriv (fun z : E ↦ A (t,z)) y = 0)
    (hContraction : (fun z : E ↦ twoToBilin (A (t,z)) (X (t,z))) =ᶠ[𝓝 y] fun z ↦ -α z)
    (hTime : ∀ a b : E, fderiv ℝ (fun z : ℝ × E ↦ twoToBilin (A z)) (t,y) (1,0) a b =
      fderiv ℝ α y a b - fderiv ℝ α y b a) (u v : E) :
    let B : ℝ × E → (E →L[ℝ] E →L[ℝ] ℝ) := fun z ↦ twoToBilin (A z)
    fderiv ℝ B (t,y) (1,X (t,y)) u v + B (t,y) (fderiv ℝ X (t,y) (0,u)) v +
      B (t,y) u (fderiv ℝ X (t,y) (0,v)) = 0 := by
  dsimp only
  let B : ℝ × E → (E →L[ℝ] E →L[ℝ] ℝ) := fun z ↦ twoToBilin (A z)
  have hT : HasFDerivAt (twoToBilin (F := E)) (twoToBilin (F := E)) (A (t,y)) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := Alt2) (F := (E →L[ℝ] E →L[ℝ] ℝ)) (twoToBilin (F := E))
  have hB : HasFDerivAt B
      ((twoToBilin (F := E)).comp (fderiv ℝ A (t,y))) (t,y) :=
    HasFDerivAt.comp (𝕜 := ℝ) (E := ℝ × E) (F := Alt2) (G := (E →L[ℝ] E →L[ℝ] ℝ))
      (t,y) hT hA.hasFDerivAt
  have hBF : HasFDerivAt B (fderiv ℝ B (t,y)) (t,y) := hB.differentiableAt.hasFDerivAt
  have hIn : HasFDerivAt (fun z : E ↦ (t,z)) (ContinuousLinearMap.inr ℝ ℝ E) y :=
    hasFDerivAt_prodMk_right t y
  have hBS : HasFDerivAt (fun z : E ↦ B (t,z))
      ((fderiv ℝ B (t,y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
    HasFDerivAt.comp (𝕜 := ℝ) (E := E) (F := ℝ × E) (G := (E →L[ℝ] E →L[ℝ] ℝ)) y hBF hIn
  have hXS := hX.hasFDerivAt.comp y hIn
  have hDer := ((hBS.clm_apply hXS).congr_of_eventuallyEq hContraction.symm).unique hα.hasFDerivAt.neg
  have hC (a b : E) : B (t,y) (fderiv ℝ X (t,y) (0,a)) b +
      fderiv ℝ B (t,y) (0,a) (X (t,y)) b = -fderiv ℝ α y a b := by
    exact congrArg (fun L : E →L[ℝ] Dual E ↦ L a b) hDer
  have hAS : DifferentiableAt ℝ (fun z : E ↦ A (t,z)) y :=
    (hA.hasFDerivAt.comp y hIn).differentiableAt
  have hSlice : fderiv ℝ (fun z : E ↦ twoToBilin (A (t,z))) y =
      (fderiv ℝ B (t,y)).comp (ContinuousLinearMap.inr ℝ ℝ E) := hBS.fderiv
  have hCyclic := twoToBilin_closed_cyclic (fun z : E ↦ A (t,z)) hAS hClosed (X (t,y)) u v
  rw [hSlice] at hCyclic
  change fderiv ℝ B (t,y) (0,X (t,y)) u v + fderiv ℝ B (t,y) (0,u) v (X (t,y)) +
    fderiv ℝ B (t,y) (0,v) (X (t,y)) u = 0 at hCyclic
  have hDskew : fderiv ℝ B (t,y) (0,u) v (X (t,y)) =
      -fderiv ℝ B (t,y) (0,u) (X (t,y)) v := by
    change fderiv ℝ (fun z : ℝ × E ↦ twoToBilin (A z)) (t,y) (0,u) v (X (t,y)) = _
    rw [joint_twoToBilin_fderiv A hA]
    exact twoToBilin_skew _ _ _
  have hSkew := twoToBilin_skew (A (t,y)) u (fderiv ℝ X (t,y) (0,v))
  have hSplit : ((1,X (t,y)) : ℝ × E) = (1,0)+(0,X (t,y)) := by simp
  change fderiv ℝ B (t,y) (1,X (t,y)) u v + B (t,y) (fderiv ℝ X (t,y) (0,u)) v +
    B (t,y) u (fderiv ℝ X (t,y) (0,v)) = 0
  rw [hSplit,map_add]
  simp only [add_apply]
  have hCu := hC u v
  have hCv := hC v u
  have hTime' := hTime u v
  change fderiv ℝ B (t,y) (1,0) u v = fderiv ℝ α y u v - fderiv ℝ α y v u at hTime'
  change B (t,y) u (fderiv ℝ X (t,y) (0,v)) = -B (t,y) (fderiv ℝ X (t,y) (0,v)) u at hSkew
  linarith only [hCyclic,hDskew,hSkew,hCu,hCv,hTime']


/-- The genuine two-form coefficient transport along any true smooth ODE
map germ, including both actual evolving tangent directions. -/
theorem coordinate_twoForm_pullback_hasDerivAt
    (B : ℝ × E → (E →L[ℝ] E →L[ℝ] ℝ)) (V : ℝ × E → E) (f : ℝ × D → E)
    {q : ℝ × D} (hf : ContDiffAt ℝ ∞ f q)
    (hB : DifferentiableAt ℝ B (q.1,f q)) (hV : DifferentiableAt ℝ V (q.1,f q))
    (hODE : dt f =ᶠ[𝓝 q] fun z => V (z.1,f z)) (u v : D) :
    HasDerivAt (fun s : ℝ => B (s,f (s,q.2)) (dx f (s,q.2) u) (dx f (s,q.2) v))
      (fderiv ℝ B (q.1,f q) (1,V (q.1,f q)) (dx f q u) (dx f q v) +
        B (q.1,f q) (fderiv ℝ V (q.1,f q) (0,dx f q u)) (dx f q v) +
        B (q.1,f q) (dx f q u) (fderiv ℝ V (q.1,f q) (0,dx f q v))) q.1 := by
  have hI : HasDerivAt (fun s : ℝ => (s,q.2)) (1,0) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have hψ := ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.1 hI).congr_deriv
    hODE.self_of_nhds
  have hG : HasDerivAt (fun s : ℝ => (s,f (s,q.2))) (1,V (q.1,f q)) q.1 :=
    (hasDerivAt_id q.1).prodMk hψ
  have hC := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := ℝ × E)
    (E := E →L[ℝ] E →L[ℝ] ℝ) q.1 hB.hasFDerivAt hG
  have hu := spatialVariation_hasDerivAt f V hf hV hODE u
  have hv := spatialVariation_hasDerivAt f V hf hV hODE v
  have H := (hC.clm_apply hu).clm_apply hv
  apply H.congr_deriv
  simp only [add_apply,Function.comp_apply]

#print axioms actual_moser_cancellation
#print axioms coordinate_twoForm_pullback_hasDerivAt
end CannasHarness.Smooth.Ch07TwoFormVariation
