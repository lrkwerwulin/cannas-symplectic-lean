import CannasHarness.Chapter28ActualMarkedFlatPrimitiveCovariance
import CannasHarness.Chapter28ActualNativeLocalFormTransport
import CannasHarness.Chapter29StandardCircleProductManifold
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace RawActualMarkedFlatRelativePrimitive
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27NativePullback
open CannasHarness.Smooth.Ch16LocalExteriorCalculus
open CannasHarness.Chapter28ActualNativeLocalFormTransport
open CannasHarness.Chapter28ActualMarkedFlatRadialHomotopy
open CannasHarness.Chapter28ActualMarkedFlatRelativePrimitive
open CannasHarness.Chapter28ActualMarkedFlatPrimitiveCovariance
open CannasHarness.Chapter29StandardCircleProductManifold

abbrev G := Unit→Circle
abbrev D := CircleProductModel Unit
abbrev V := ℝ×ℝ
abbrev E := D×V
def A : Opens V := ⊤
def zA : A := ⟨0,trivial⟩
def oneA : A := ⟨(1,0),trivial⟩
abbrev M := G×A
local notation "IG" => 𝓘(ℝ,D)
local notation "IV" => 𝓘(ℝ,V)
local notation "IF" => 𝓘(ℝ,E)
local instance gChart : ChartedSpace D G := standardCircleProductChartedSpace Unit
local instance gLie : LieGroup IG ∞ G := standardCircleProductLieGroup Unit
local instance mChart : ChartedSpace E M := prodChartedSpace D G V A
local instance mSmooth : IsManifold IF ∞ M := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=IG) (I':=IV) (n:=∞) G A

def rawArea : V[⋀^Fin 2]→L[ℝ]ℝ where
  toFun v := (v 0).1*(v 1).2-(v 0).2*(v 1).1
  map_update_add' v i x y := by
    fin_cases i <;> simp <;> ring
  map_update_smul' v i a x := by
    fin_cases i <;> simp [smul_eq_mul] <;> ring
  map_eq_zero_of_eq' v i j h hne := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · change v 0=v 1 at h
      rw [h]; ring
    · change v 1=v 0 at h
      rw [h]; ring
    · exact (hne rfl).elim
  cont := ((continuous_fst.comp (continuous_apply 0)).mul (continuous_snd.comp (continuous_apply 1))).sub
    ((continuous_snd.comp (continuous_apply 0)).mul (continuous_fst.comp (continuous_apply 1)))

def rawBaseArea : Form V V 2 := fun _↦rawArea
theorem rawBaseArea_smooth : rawBaseArea.IsSmooth := by
  intro p
  rw [inChart_model]
  exact contDiffOn_const
theorem rawBaseArea_closed : rawBaseArea.IsClosed := by
  intro p y _hy
  rw [inChart_model]
  unfold rawBaseArea extDerivWithin
  rw [fderivWithin_const_apply,←ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
  exact map_zero _

def rawSquareMap (p : V) : V := ((1/2:ℝ)*(p.1*p.1),p.2)
def rawReadout (p : M) : V := rawSquareMap p.2.val
theorem rawReadout_smooth : ContMDiff IF IV ∞ rawReadout := by
  have h : ContDiff ℝ ∞ rawSquareMap :=
    (contDiff_const.mul (contDiff_fst.mul contDiff_fst)).prodMk contDiff_snd
  rw [modelWithCornersSelf_prod]
  exact h.contMDiff.comp (contMDiff_subtype_val.comp contMDiff_snd)

theorem rawSquareMap_jet (x : V) :
    HasFDerivAt rawSquareMap ((x.1•ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) x := by
  let P := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Q := ContinuousLinearMap.snd ℝ ℝ ℝ
  let T : V→L[ℝ]V := ((1/2:ℝ) • (x.1•P+x.1•P)).prod Q
  have hp := P.hasFDerivAt (x:=x)
  have hq := Q.hasFDerivAt (x:=x)
  have hj : HasFDerivAt rawSquareMap T x := ((hp.mul hp).const_mul (1/2:ℝ)).prodMk hq
  have hT : T=(x.1•P).prod Q := by
    apply ContinuousLinearMap.ext
    intro u
    apply Prod.ext
    · change (1/2:ℝ)*(x.1*u.1+x.1*u.1)=x.1*u.1
      ring
    · rfl
  exact hT ▸ hj

theorem rawReadout_jet (p : M) :
    let df : E→L[ℝ]V := mfderiv IF IV rawReadout p
    ∀ u : E,df u=(p.2.val.1*u.2.1,u.2.2) := by
  let s : M→A := Prod.snd
  let q : A→V := Subtype.val
  let p₀ := q (s p)
  have hs : MDifferentiableAt IF IV s p := by
    rw [modelWithCornersSelf_prod]
    exact mdifferentiableAt_snd
  have hsq : ContMDiff IV IV ∞ q := contMDiff_subtype_val
  have hq : MDifferentiableAt IV IV q (s p) := hsq.mdifferentiableAt (by simp)
  have hqD : (mfderiv IV IV q (s p) : V→L[ℝ]V)=ContinuousLinearMap.id ℝ V :=
    actualNativeOpenSubtype_mfderiv A (s p)
  have hsD : (mfderiv IF IV s p : E→L[ℝ]V)=ContinuousLinearMap.snd ℝ D V := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_snd
  have hQ : (mfderiv IF IV (q ∘ s) p : E→L[ℝ]V)=ContinuousLinearMap.snd ℝ D V := by
    have h : (mfderiv IF IV (q ∘ s) p : E→L[ℝ]V)=
        (mfderiv IV IV q (s p) : V→L[ℝ]V).comp (mfderiv IF IV s p : E→L[ℝ]V) :=
      mfderiv_comp p hq hs
    exact h.trans ((congrArg₂ (fun A : V→L[ℝ]V↦fun B : E→L[ℝ]V↦A.comp B) hqD hsD).trans
      (ContinuousLinearMap.id_comp _))
  have hf := (rawSquareMap_jet p₀).hasMFDerivAt
  have h := (hf.comp p (hq.comp p hs).hasMFDerivAt).mfderiv
  let F : V→L[ℝ]V := (p₀.1•ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hd : (mfderiv IF IV rawReadout p : E→L[ℝ]V)=F.comp (ContinuousLinearMap.snd ℝ D V) :=
    h.trans (congrArg (fun A : E→L[ℝ]V↦F.comp A) hQ)
  change ∀u : E,(mfderiv IF IV rawReadout p : E→L[ℝ]V) u=_
  intro u
  exact congrArg (fun A : E→L[ℝ]V↦A u) hd

def rawDelta : Form E M 2 := Form.pullback (E:=E) rawReadout rawBaseArea

theorem rawDelta_zero_orbit (l : G) : rawDelta (l,zA)=0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  let v₀ : Fin 2→E := v
  let X : E→L[ℝ]V := mfderiv IF IV rawReadout (l,zA)
  change (X (v₀ 0)).1*(X (v₀ 1)).2-(X (v₀ 0)).2*(X (v₀ 1)).1=0
  have h0 : X (v₀ 0)=(zA.val.1*(v₀ 0).2.1,(v₀ 0).2.2) := rawReadout_jet (l,zA) (v₀ 0)
  have h1 : X (v₀ 1)=(zA.val.1*(v₀ 1).2.1,(v₀ 1).2.2) := rawReadout_jet (l,zA) (v₀ 1)
  rw [h0,h1]
  simp [zA]

/-- A real nonzero closed form, not the zero input: at the transverse
point (1,0) its native oriented coefficient is exactly one. -/
theorem rawDelta_literal_nonzero :
    rawDelta ((1:G),oneA) ![(0,(1,0)),(0,(0,1))]=1 := by
  let p : M := (1,oneA)
  let F : E→L[ℝ]V := mfderiv IF IV rawReadout p
  change (F (0,(1,0))).1*(F (0,(0,1))).2-(F (0,(1,0))).2*(F (0,(0,1))).1=1
  have h0 := rawReadout_jet p (0,(1,0))
  have h1 := rawReadout_jet p (0,(0,1))
  change F (0,(1,0))=_ at h0
  change F (0,(0,1))=_ at h1
  rw [h0,h1]
  norm_num [p,oneA]

/-- Actual nonzero δ on the real marked stock circle over the
two-dimensional normal space. Its original native primitive is
smooth, exactly differentiates to δ, and vanishes on the full
genuine circle orbit at zero. -/
theorem raw_actual_marked_relative_primitive :
    let α := actualMarkedRelativePrimitive A zA rawDelta
    α.IsSmooth ∧ Form.exteriorDerivative α=rawDelta ∧ ∀ l : G,α (l,zA)=0 := by
  have hA : Convex ℝ (A:Set V) := convex_univ
  exact actualMarkedRelativePrimitive_exact A hA zA rfl rawDelta
    (native_pullback_smooth rawReadout rawReadout_smooth rawBaseArea rawBaseArea_smooth)
    (native_pullback_closed rawReadout rawReadout_smooth rawBaseArea rawBaseArea_smooth rawBaseArea_closed)
    rawDelta_zero_orbit

/-- Actual rotation of the circle factor leaves the nonzero model
form and its constructed relative primitive invariant. -/
theorem raw_actual_marked_primitive_rotation_invariant :
    let g : G := fun _↦Circle.exp Real.pi
    let f := actualMarkedOpenLinearAction A g (ContinuousLinearMap.id ℝ V) (fun _ h↦h)
    Form.pullback (E:=E) (F:=E) f (actualMarkedRelativePrimitive A zA rawDelta)=
      actualMarkedRelativePrimitive A zA rawDelta := by
  let g : G := fun _↦Circle.exp Real.pi
  let f : M→M := actualMarkedOpenLinearAction A g (ContinuousLinearMap.id ℝ V) (fun _ h↦h)
  have hA : Convex ℝ (A:Set V) := convex_univ
  have hs : ContMDiff IF IF ∞ f := by
    rw [modelWithCornersSelf_prod]
    exact actualMarkedOpenLinearAction_contMDiff A zA g _ _
  have he : rawReadout ∘ f=rawReadout := rfl
  have hInv : Form.pullback (E:=E) (F:=E) f rawDelta=rawDelta := by
    funext p
    have h := actualNativeForm_pullback_comp_at f rawReadout rawBaseArea p
      (hs.mdifferentiableAt (by simp)) (rawReadout_smooth.mdifferentiableAt (by simp))
    rw [he] at h
    exact h.symm
  exact actualMarkedRelativePrimitive_covariant A hA zA rfl rawDelta
    (native_pullback_smooth rawReadout rawReadout_smooth rawBaseArea rawBaseArea_smooth)
    g (ContinuousLinearMap.id ℝ V) (fun _ h↦h) hInv

end RawActualMarkedFlatRelativePrimitive

#print axioms CannasHarness.Chapter28ActualMarkedFlatRelativePrimitive.actualMarkedRelativePrimitive
#print axioms CannasHarness.Chapter28ActualMarkedFlatRelativePrimitive.actualMarkedFlatRelative_native_smooth_homotopy
#print axioms CannasHarness.Chapter28ActualMarkedFlatRelativePrimitive.actualMarkedRelativePrimitive_exact
#print axioms CannasHarness.Chapter28ActualMarkedFlatPrimitiveCovariance.actualMarkedRelativePrimitive_covariant
#print axioms RawActualMarkedFlatRelativePrimitive.rawDelta_literal_nonzero
#print axioms RawActualMarkedFlatRelativePrimitive.raw_actual_marked_relative_primitive
#print axioms RawActualMarkedFlatRelativePrimitive.raw_actual_marked_primitive_rotation_invariant
