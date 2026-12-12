import CannasHarness.Chapter28ActualNativeMarkedSupportedSuspension
import CannasHarness.Chapter30ActualSmoothCompleteAutonomousFlow
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Filter Manifold Bundle
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualNativeMarkedCompactFlow
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27NativeCompactFlow
open CannasHarness.Smooth.Ch30ActualCircleCoupling
open CannasHarness.Chapter28ActualNativeMarkedSupportedSuspension

section Commutes
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)

/-- An actual smooth map whose native derivative intertwines a
complete field commutes with its entire actual flow. No group
bundling or smoothness of a simultaneous action is needed here. -/
theorem actualNativeCompleteFlow_commutes_smooth_map
    (V : SmoothVectorField E M) (F : ActualNativeCompleteFlow V)
    (f : M→M) (hf : ContMDiff IE IE ∞ f)
    (h : ∀ x : M,(show E from V.atPoint (f x))=
        (show E→L[ℝ]E from mfderiv IE IE f x) (V.atPoint x))
    (x : M) (t : ℝ) :
    F.eval (f x,t)=f (F.eval (x,t)) := by
  let u : ℝ→M := fun s↦f (F.eval (x,s))
  let v : ℝ→M := fun s↦F.eval (f x,s)
  have hu : IsMIntegralCurve (I:=IE) u V.atPoint := by
    intro s
    let p := F.eval (x,s)
    let J : E→L[ℝ]E := mfderiv IE IE f p
    let w : E := V.atPoint p
    let z : E := V.atPoint (f p)
    have hJ : J w=z := (h p).symm
    have hD : HasMFDerivAt IR IE u s (J.comp ((1:ℝ→L[ℝ]ℝ).smulRight w)) :=
      (hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp s (F.derivative x s)
    have he : J.comp ((1:ℝ→L[ℝ]ℝ).smulRight w)=(1:ℝ→L[ℝ]ℝ).smulRight z := by
      apply ContinuousLinearMap.ext
      intro y
      change J (y • w)=y • z
      rw [map_smul,hJ]
    exact he ▸ hD
  have hv : IsMIntegralCurve (I:=IE) v V.atPoint := F.derivative (f x)
  have h0 : v 0=u 0 := by dsimp [v,u]; rw [F.zero,F.zero]
  exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀:=0)
    (native_field_contMDiff_one V) hv hu h0) t
end Commutes

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => ((IE).prod (IR))
local notation "IT" => 𝓘(ℝ,E×ℝ)
local instance productCharts : ChartedSpace (E×ℝ) (M×ℝ) := prodChartedSpace E M ℝ ℝ
local instance selfProductSmooth : IsManifold IT ∞ (M×ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=IE) (I':=IR) (n:=∞) M ℝ

/-- The actual supported suspension has a genuinely complete,
jointly C∞ native flow, with no assumption that the original
spatial manifold itself is compact. -/
theorem exists_actualNativeMarkedCompactFlow [FiniteDimensional ℝ E]
    (X : ℝ→M→E) (U : Set (M×ℝ)) (hU : IsOpen U)
    (hX : ContMDiffOn IP (IE).tangent ∞
      (fun q : M×ℝ↦(⟨q.1,X q.2 q.1⟩ : TangentBundle IE M)) U)
    (b : M×ℝ→ℝ) (hb : ContMDiff IP IR ∞ b) (hBU : tsupport b⊆U)
    (hK : IsCompact (tsupport b)) :
    let V := actualNativeMarkedSupportedSuspension X U hU hX b hb hBU
    ∃ F : ActualNativeCompleteFlow V,ContMDiff ((IT).prod (IR)) IT ∞ F.eval :=
  actual_native_smooth_compactly_supported_complete_flow _
    (actualNativeMarkedSupportedSuspension_compact X U hU hX b hb hBU hK)

/-- The actual complete supported flow intertwines the genuine
given native marked action and leaves the added clock untouched
as an action coordinate. This is derived by actual ODE uniqueness. -/
theorem actualNativeMarkedCompactFlow_covariant
    (X : ℝ→M→E) (U : Set (M×ℝ)) (hU : IsOpen U)
    (hX : ContMDiffOn IP (IE).tangent ∞
      (fun q : M×ℝ↦(⟨q.1,X q.2 q.1⟩ : TangentBundle IE M)) U)
    (b : M×ℝ→ℝ) (hb : ContMDiff IP IR ∞ b) (hBU : tsupport b⊆U)
    (F : ActualNativeCompleteFlow (actualNativeMarkedSupportedSuspension X U hU hX b hb hBU))
    (f : M→M) (hf : ContMDiff IE IE ∞ f)
    (hbEq : ∀ q : M×ℝ,b (f q.1,q.2)=b q)
    (hXEq : ∀ q : M×ℝ,q∈U → X q.2 (f q.1)=
      (show E→L[ℝ]E from mfderiv IE IE f q.1) (X q.2 q.1))
    (q : M×ℝ) (t : ℝ) :
    F.eval ((f q.1,q.2),t)=(f (F.eval (q,t)).1,(F.eval (q,t)).2) := by
  let a : M×ℝ→M×ℝ := fun p↦(f p.1,p.2)
  have ha : ContMDiff IT IT ∞ a := by
    rw [modelWithCornersSelf_prod]
    exact (hf.comp contMDiff_fst).prodMk contMDiff_snd
  exact actualNativeCompleteFlow_commutes_smooth_map _ F a ha
    (actualNativeMarkedSupportedSuspension_covariant X U hU hX b hb hBU f hf hbEq hXEq) q t

/-- At a true spatial zero of the relative field the actual complete
supported flow stays on the same spatial point and translates the
clock on the entire genuine open plateau interval. -/
theorem actualNativeMarkedCompactFlow_fixed_clock_line
    (X : ℝ→M→E) (U : Set (M×ℝ)) (hU : IsOpen U)
    (hX : ContMDiffOn IP (IE).tangent ∞
      (fun q : M×ℝ↦(⟨q.1,X q.2 q.1⟩ : TangentBundle IE M)) U)
    (b : M×ℝ→ℝ) (hb : ContMDiff IP IR ∞ b) (hBU : tsupport b⊆U)
    (F : ActualNativeCompleteFlow (actualNativeMarkedSupportedSuspension X U hU hX b hb hBU))
    (x : M) (u a c : ℝ) (h0 : (0:ℝ)∈Ioo a c)
    (hx : ∀ t∈Ioo a c,X (u+t) x=0)
    (hbOne : ∀ t∈Ioo a c,b (x,u+t)=1)
    (t : ℝ) (ht : t∈Ioo a c) :
    F.eval ((x,u),t)=(x,u+t) := by
  let V := actualNativeMarkedSupportedSuspension X U hU hX b hb hBU
  let v : ℝ→M×ℝ := fun s↦(x,u+s)
  have hv : IsMIntegralCurveOn (I:=IT) v V.atPoint (Ioo a c) := by
    intro s hs
    have ha : HasFDerivAt (fun k : ℝ↦u+k) (1:ℝ→L[ℝ]ℝ) s :=
      (hasFDerivAt_id (𝕜:=ℝ) s).const_add u
    have hb' : HasMFDerivAt IR IP v s ((0:ℝ→L[ℝ]E).prod (1:ℝ→L[ℝ]ℝ)) :=
      (hasMFDerivAt_const (I:=IR) (I':=IE) x s).prodMk ha.hasMFDerivAt
    have he : ((0:ℝ→L[ℝ]E).prod (1:ℝ→L[ℝ]ℝ))=
        (1:ℝ→L[ℝ]ℝ).smulRight (show E×ℝ from V.atPoint (v s)) := by
      apply ContinuousLinearMap.ext
      intro y
      change (0,y)=y • (b (x,u+s) • (X (u+s) x,(1:ℝ)))
      rw [hx s hs,hbOne s hs,one_smul]
      simp
    rw [modelWithCornersSelf_prod]
    exact (he ▸ hb').hasMFDerivWithinAt
  have hF : IsMIntegralCurveOn (I:=IT) (fun s↦F.eval ((x,u),s)) V.atPoint (Ioo a c) :=
    (F.derivative (x,u)).isMIntegralCurveOn (Ioo a c)
  have hSame : F.eval ((x,u),0)=v 0 := (F.zero _).trans (by simp [v])
  exact actual_native_flow_eq_on_interval V _ v a c 0 h0 hF hv hSame ht

end CannasHarness.Chapter28ActualNativeMarkedCompactFlow
