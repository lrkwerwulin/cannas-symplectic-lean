import CannasHarness.Chapter18ActualCompactBandPeriodTranslationSymplectic
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-! The *full* actual ordered endpoint tensor. Its horizontal block is
the real section pullback: transport it by actual fixed-time Hamiltonian
maps, not by an asserted Darboux chart. The mixed block computes the
genuine signed coordinate wedge on every pair of tangent vectors. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch18JointRegular

section two
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The actual continuous alternating wedge of two real covectors. -/
def realCovectorWedge (α β : V→L[ℝ]ℝ) : V [⋀^Fin 2]→L[ℝ]ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    (α.smulRight (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0:Fin 1) β))

theorem realCovectorWedge_eval (α β : V→L[ℝ]ℝ) (u v : V) :
    realCovectorWedge α β ![u,v] = α u * β v - α v * β u := by
  have h0 : (0:Fin 2).removeNth (![u,v] : Fin 2→V) = ![v] := by
    funext i; fin_cases i; rfl
  have h1 : (1:Fin 2).removeNth (![u,v] : Fin 2→V) = ![u] := by
    funext i; fin_cases i; rfl
  rw [realCovectorWedge,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  simp [h0,h1,sub_eq_add_neg,smul_eq_mul]

theorem realTwoTensor_add_first (W : V [⋀^Fin 2]→L[ℝ]ℝ) (u v w : V) :
    W ![u+v,w] = W ![u,w]+W ![v,w] := by
  let a : Fin 2→V := ![0,w]
  have he (x : V) : Function.update a 0 x = ![x,w] := by
    funext i
    fin_cases i <;> simp [a,Function.update]
  have h := W.toAlternatingMap.map_update_add a (0:Fin 2) u v
  rw [he,he,he] at h
  exact h

theorem realTwoTensor_swap (W : V [⋀^Fin 2]→L[ℝ]ℝ) (u v : V) :
    W ![u,v] = -W ![v,u] := by
  have he : (![v,u] : Fin 2→V) ∘ Equiv.swap (0:Fin 2) 1 = ![u,v] := by
    funext i
    fin_cases i <;> simp [Function.comp_apply]
  have h := W.toAlternatingMap.map_swap (![v,u] : Fin 2→V) (by decide : (0:Fin 2) ≠ 1)
  rw [he] at h
  exact h

theorem realTwoTensor_add_second (W : V [⋀^Fin 2]→L[ℝ]ℝ) (u v w : V) :
    W ![u,v+w] = W ![u,v]+W ![u,w] := by
  rw [realTwoTensor_swap W u (v+w),realTwoTensor_add_first,neg_add,
    ←realTwoTensor_swap W u v,←realTwoTensor_swap W u w]

theorem realTwoTensor_ext_pair {V₁ V₂ : V [⋀^Fin 2]→L[ℝ]ℝ}
    (h : ∀ u v : V, V₁ ![u,v] = V₂ ![u,v]) : V₁=V₂ := by
  apply ContinuousAlternatingMap.ext
  intro w
  have he : w = ![w 0,w 1] := by funext i; fin_cases i <;> rfl
  conv_lhs => rw [he]
  conv_rhs => rw [he]
  exact h (w 0) (w 1)

end two

variable {n : ℕ} {E M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n→ℝ)
local notation "IY" => 𝓘(ℝ,Fin n→ℝ)
local notation "IYY" => 𝓘(ℝ,(Fin n→ℝ) × (Fin n→ℝ))

def actualBaseCoordinateCLM (i : Fin n) : (Y×Y)→L[ℝ]ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i : Y→L[ℝ]ℝ).comp (ContinuousLinearMap.fst ℝ Y Y)

def actualTimeCoordinateCLM (i : Fin n) : (Y×Y)→L[ℝ]ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i : Y→L[ℝ]ℝ).comp (ContinuousLinearMap.snd ℝ Y Y)

namespace ActualJointHamiltonianData

variable (H : ActualJointHamiltonianData n E M)
variable {c : Fin n → ℝ}
variable (D : JointRegularAtlasData (E := E) (Fin n → ℝ) (actualJointIntegralMap H.f) c)

def actualRegularSectionSymplecticPullback (p : H.level c) : Form Y Y 2 :=
  fun b => (H.form.form (D.actualNearbyLevelSection p b)).compContinuousLinearMap
    (mfderiv IY IM (D.actualNearbyLevelSection p) b)

theorem actualBaseTimeSymplecticPullback_horizontal (p : H.level c) (C : Opens Y)
    (hC : ∀ b∈C, CompactSpace (H.level b)) (z : Y×Y)
    (hz : z∈H.actualBaseTimeDomain D p C) (u v : Y) :
    Form.eval₂ (H.actualBaseTimeSymplecticPullback D p) z (u,0) (v,0) =
      Form.eval₂ (H.actualRegularSectionSymplecticPullback D p) z.1 u v := by
  let F := H.actualBaseTimeEndpoint D p
  let σ := D.actualNearbyLevelSection p
  let j : Y → (Y×Y) := ContinuousLinearMap.inl ℝ Y Y
  let b := z.1
  have hz₀ : j b ∈ H.actualBaseTimeDomain D p C := hz
  have hj : HasMFDerivAt IY IYY j b (ContinuousLinearMap.inl ℝ Y Y) :=
    (ContinuousLinearMap.inl ℝ Y Y).hasFDerivAt.hasMFDerivAt
  have hMain := H.actualBaseTimeEndpoint_smooth_integral_law D p C hC
  have hFD := (hMain.2.1.contMDiffAt (hMain.1.mem_nhds hz₀)).mdifferentiableAt (by simp : (∞:WithTop ℕ∞)≠0)
  have hjVal (x : Y) : j x = (x,(0:Y)) := rfl
  have hEq : F ∘ j = σ := by
    funext x
    rw [Function.comp_apply,hjVal]
    unfold F actualBaseTimeEndpoint actualAmbientJointEndpoint σ
    exact orderedNativeClocks_apply_zero H.clock H.clock_zero (D.actualNearbyLevelSection p x)
  have h := actualCompactPeriod_pullback_chain_at (E := Y) (F := Y×Y) (G := E) j F H.form.form
    b hj.mdifferentiableAt hFD
  change Form.pullback (F ∘ j) H.form.form b =
    ((Form.pullback F H.form.form) (j b)).compContinuousLinearMap (mfderiv IY IYY j b) at h
  rw [hEq,hj.mfderiv] at h
  have hT := H.actualBaseTimeSymplecticPullback_constant_time_translation D p C hC (j b) hz₀ z.2
  have hzJ : ((j b).1, (j b).2 + z.2) = z := by
    change (z.1,(0:Y)+z.2) = z
    rw [zero_add]
  rw [hzJ] at hT
  have he := congrArg (fun a : Y [⋀^Fin 2]→L[ℝ]ℝ => a ![u,v]) h
  have huv : (⇑(ContinuousLinearMap.inl ℝ Y Y)) ∘ (![u,v] : Fin 2→Y) =
      (![(u,0),(v,0)] : Fin 2→Y×Y) := by
    funext i
    fin_cases i <;> rfl
  change (H.actualRegularSectionSymplecticPullback D p b) ![u,v] =
    (H.actualBaseTimeSymplecticPullback D p (j b))
      ((⇑(ContinuousLinearMap.inl ℝ Y Y)) ∘ (![u,v] : Fin 2→Y)) at he
  rw [huv] at he
  exact (congrArg (fun a : (Y×Y)[⋀^Fin 2]→L[ℝ]ℝ => a ![(u,0),(v,0)]) hT).trans he.symm

theorem actualBaseTimeSymplecticPullback_full_eval (p : H.level c) (C : Opens Y)
    (hC : ∀ b∈C, CompactSpace (H.level b)) (z : Y×Y) (hz : z∈H.actualBaseTimeDomain D p C)
    (u v : Y×Y) :
    Form.eval₂ (H.actualBaseTimeSymplecticPullback D p) z u v =
      Form.eval₂ (H.actualRegularSectionSymplecticPullback D p) z.1 u.1 v.1 +
        ∑ i : Fin n, (u.2 i * v.1 i - v.2 i * u.1 i) := by
  let W : (Y×Y)[⋀^Fin 2]→L[ℝ]ℝ := H.actualBaseTimeSymplecticPullback D p z
  let a : Y×Y := (u.1,0)
  let b : Y×Y := (0,u.2)
  let d : Y×Y := (v.1,0)
  let e : Y×Y := (0,v.2)
  have hu : u = a+b := by exact Prod.ext (add_zero _).symm (zero_add _).symm
  have hv : v = d+e := by exact Prod.ext (add_zero _).symm (zero_add _).symm
  have h₀ : W ![u,v] = (W ![a,d]+W ![a,e])+(W ![b,d]+W ![b,e]) := by
    calc
      W ![u,v] = W ![a+b,d+e] := congrArg₂ (fun x y => W ![x,y]) hu hv
      _ = _ := by rw [realTwoTensor_add_first W,realTwoTensor_add_second W,realTwoTensor_add_second W]
  have hβ : W ![a,d] = Form.eval₂ (H.actualRegularSectionSymplecticPullback D p) z.1 u.1 v.1 :=
    H.actualBaseTimeSymplecticPullback_horizontal D p C hC z hz u.1 v.1
  have hm (q : Y) (r : Y×Y) : W ![(0,q),r] = ∑ i : Fin n, q i * r.1 i :=
    H.actualBaseTimeSymplecticPullback_mixed D p C hC z hz q r
  have hUp : W ![b,d] = ∑ i : Fin n,u.2 i*v.1 i := hm u.2 d
  have hDn : W ![a,e] = -(∑ i : Fin n,v.2 i*u.1 i) :=
    (realTwoTensor_swap W a e).trans (congrArg Neg.neg (hm v.2 a))
  have hVv : W ![b,e] = 0 := by
    have h := hm u.2 e
    change W ![b,e] = ∑ i : Fin n,u.2 i*(0:ℝ) at h
    simpa only [mul_zero,Finset.sum_const_zero] using h
  change W ![u,v] = _
  rw [h₀,hβ,hUp,hDn,hVv,Finset.sum_sub_distrib]
  ring

/-- Equality is of the full fiber tensor, not merely of its horizontal
restriction or a preassigned canonical block. -/
theorem actualBaseTimeSymplecticPullback_full_tensor (p : H.level c) (C : Opens Y)
    (hC : ∀ b∈C, CompactSpace (H.level b)) (z : Y×Y) (hz : z∈H.actualBaseTimeDomain D p C) :
    (show (Y×Y)[⋀^Fin 2]→L[ℝ]ℝ from H.actualBaseTimeSymplecticPullback D p z) =
      (show (Y×Y)[⋀^Fin 2]→L[ℝ]ℝ from Form.pullback (E := Y×Y) (F := Y)
        (Prod.fst : Y×Y→Y) (H.actualRegularSectionSymplecticPullback D p) z) +
        ∑ i : Fin n, realCovectorWedge (actualTimeCoordinateCLM i) (actualBaseCoordinateCLM i) := by
  apply realTwoTensor_ext_pair (V := Y×Y)
  intro u v
  change Form.eval₂ (H.actualBaseTimeSymplecticPullback D p) z u v = _
  rw [H.actualBaseTimeSymplecticPullback_full_eval D p C hC z hz u v]
  have hH : Form.eval₂ (Form.pullback (E := Y×Y) (F := Y) (Prod.fst : Y×Y→Y) (H.actualRegularSectionSymplecticPullback D p)) z u v =
      Form.eval₂ (H.actualRegularSectionSymplecticPullback D p) z.1 u.1 v.1 := by
    rw [actualCompactPeriod_pullback_eval₂]
    have hD := (ContinuousLinearMap.fst ℝ Y Y).hasFDerivAt (x := z)
    change HasFDerivAt (Prod.fst : Y×Y→Y) (ContinuousLinearMap.fst ℝ Y Y) z at hD
    rw [hD.hasMFDerivAt.mfderiv]
    rfl
  change _ = Form.eval₂ (Form.pullback (E := Y×Y) (F := Y) (Prod.fst : Y×Y→Y) (H.actualRegularSectionSymplecticPullback D p)) z u v +
    (∑ i : Fin n, realCovectorWedge (actualTimeCoordinateCLM i) (actualBaseCoordinateCLM i)) ![u,v]
  rw [hH]
  apply congrArg (fun t : ℝ => Form.eval₂ (H.actualRegularSectionSymplecticPullback D p) z.1 u.1 v.1 + t)
  rw [ContinuousAlternatingMap.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => (realCovectorWedge_eval (actualTimeCoordinateCLM i) (actualBaseCoordinateCLM i) u v).symm)

end ActualJointHamiltonianData

#print axioms realCovectorWedge_eval
#print axioms ActualJointHamiltonianData.actualBaseTimeSymplecticPullback_horizontal
#print axioms ActualJointHamiltonianData.actualBaseTimeSymplecticPullback_full_eval
#print axioms ActualJointHamiltonianData.actualBaseTimeSymplecticPullback_full_tensor
end CannasHarness.Smooth.Ch18JointRegular
