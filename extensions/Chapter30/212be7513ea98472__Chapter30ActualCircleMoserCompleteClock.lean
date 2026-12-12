import CannasHarness.Chapter30ActualCircleCompactMoserSuspension
import CannasHarness.Chapter30ActualCompleteFlowMomentAndEquivariance

/-! An actual joint C∞ complete autonomous flow of the original
compactly cut off suspension. The genuine original moment is
constant globally; with a small original moment, the separate
clock is translated exactly on a genuine two-sided buffered
time interval by actual scalar ODE uniqueness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace Bundle Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch27NativeCompactFlow

variable {δ ε : ℝ} {G F Z : Type*}
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IH" => 𝓘(ℝ,F×ℝ)
local notation "IK" => ModelWithCorners.prod IH IR
local notation "IP" => 𝓘(ℝ,(F×ℝ)×ℝ)
local notation "N" => Z×nativeMomentInterval δ
local notation "L" => N×ℝ

local instance (priority := 10) actualMoserClockBase : ChartedSpace (F×ℝ) N :=
  prodChartedSpace F Z ℝ (nativeMomentInterval δ)
local instance (priority := 10) actualMoserClockProd : ChartedSpace ((F×ℝ)×ℝ) L :=
  prodChartedSpace (F×ℝ) N ℝ ℝ

def actualNativeCircleMoserSpacetimeMoment (q : L) : ℝ := (q.1.2:ℝ)

theorem actual_native_moser_spacetime_moment_smooth :
    ContMDiff IP IR ∞ (actualNativeCircleMoserSpacetimeMoment (δ:=δ) (Z:=Z)) := by
  rw [modelWithCornersSelf_prod]
  exact actual_native_cylinder_time_smooth.comp contMDiff_fst

theorem actual_native_moser_spacetime_moment_jet (q : L) (u : (F×ℝ)×ℝ) :
    (show ℝ from mfderiv IP IR (actualNativeCircleMoserSpacetimeMoment (δ:=δ) (Z:=Z)) q u)=u.1.2 := by
  rw [modelWithCornersSelf_prod]
  let x : N→ℝ := actualNativeCylinderTime
  have h : (show ((F×ℝ)×ℝ)→L[ℝ] ℝ from mfderiv IK IR (actualNativeCircleMoserSpacetimeMoment (δ:=δ) (Z:=Z)) q)=
      (show (F×ℝ)→L[ℝ] ℝ from mfderiv IH IR x q.1).comp
        (show ((F×ℝ)×ℝ)→L[ℝ] (F×ℝ) from mfderiv IK IH (Prod.fst : L→N) q) :=
    mfderiv_comp q (actual_native_cylinder_time_smooth.mdifferentiableAt (by simp))
      mdifferentiableAt_fst
  rw [actual_native_cylinder_time_derivative,mfderiv_fst] at h
  exact congrArg (fun T : ((F×ℝ)×ℝ)→L[ℝ] ℝ => T u) h

theorem actual_native_moser_spacetime_clock_smooth : ContMDiff IP IR ∞ (Prod.snd : L→ℝ) := by
  rw [modelWithCornersSelf_prod]; exact contMDiff_snd

theorem actual_native_moser_spacetime_clock_jet (q : L) (u : (F×ℝ)×ℝ) :
    (show ℝ from mfderiv IP IR (Prod.snd : L→ℝ) q u)=u.2 := by
  rw [modelWithCornersSelf_prod,mfderiv_snd]
  rfl

variable [IsManifold 𝓘(ℝ,F) ∞ Z]
local instance actualMoserClockBaseMani : IsManifold IH ∞ N := by
  have h : IsManifold (ModelWithCorners.prod 𝓘(ℝ,F) IR) ∞ N := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h
local instance actualMoserClockProdMani : IsManifold IP ∞ L := by
  have h : IsManifold IK ∞ L := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

private theorem native_actual_suspension_scalar_deriv
    (V : SmoothVectorField ((F×ℝ)×ℝ) L) (Φ : ActualNativeCompleteFlow V)
    (x : L→ℝ) (hx : ContMDiff IP IR ∞ x) (p : L) (s : ℝ) :
    HasDerivAt (fun t => x (Φ.eval (p,t)))
      (show ℝ from mfderiv IP IR x (Φ.eval (p,s)) (V.atPoint (Φ.eval (p,s)))) s := by
  let q := Φ.eval (p,s)
  let A : ((F×ℝ)×ℝ)→L[ℝ] ℝ := mfderiv IP IR x q
  have hd := ((hx.mdifferentiableAt (by simp)).hasMFDerivAt.comp s (Φ.derivative p s)).hasFDerivAt
  have he : A.comp ((1 : ℝ→L[ℝ] ℝ).smulRight (V.atPoint q)) =
      (1 : ℝ→L[ℝ] ℝ).smulRight (A (V.atPoint q)) := by
    apply ContinuousLinearMap.ext
    intro t
    change A (t • V.atPoint q)=t • A (V.atPoint q)
    rw [map_smul]
  have hD : HasFDerivAt (fun t => x (Φ.eval (p,t)))
      ((1 : ℝ→L[ℝ] ℝ).smulRight (A (V.atPoint q))) s := he ▸ hd
  have hReal := hD.hasDerivAt
  change HasDerivAt (fun t => x (Φ.eval (p,t))) ((1:ℝ) • A (V.atPoint q)) s at hReal
  change HasDerivAt (fun t => x (Φ.eval (p,t))) (A (V.atPoint q)) s
  simpa only [one_smul] using hReal

theorem actual_native_circle_moser_complete_flow_preserves_moment
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε)
    (Φ : ActualNativeCompleteFlow (actualNativeCircleMoserSuspension φ Γ σ P t₀ h))
    (q : L) (s : ℝ) :
    ((Φ.eval (q,s)).1.2:ℝ)=(q.1.2:ℝ) := by
  let V := actualNativeCircleMoserSuspension φ Γ σ P t₀ h
  let x : L→ℝ := actualNativeCircleMoserSpacetimeMoment
  let f := fun t => x (Φ.eval (q,t))
  have hD (t : ℝ) : HasDerivAt f 0 t := by
    have hF := native_actual_suspension_scalar_deriv V Φ x actual_native_moser_spacetime_moment_smooth q t
    have he : (show ℝ from mfderiv IP IR x (Φ.eval (q,t)) (V.atPoint (Φ.eval (q,t))))=0 :=
      (actual_native_moser_spacetime_moment_jet (Φ.eval (q,t)) (V.atPoint (Φ.eval (q,t)))).trans
        (actual_native_circle_moser_suspension_zero_moment φ Γ σ P t₀ h (Φ.eval (q,t)))
    exact he ▸ hF
  have hf : f s=f 0 := is_const_of_deriv_eq_zero
    (fun t => (hD t).differentiableAt) (fun t => (hD t).deriv) s 0
  change x (Φ.eval (q,s))=x q
  exact hf.trans (congrArg x (Φ.zero q))

/-- Native scalar clock on the true unweighted moment plateau. -/
def actualNativeCircleMoserScalarClock : SmoothVectorField ℝ ℝ := by
  let g : ℝ→ModelProd ℝ ℝ := fun t => (t,actualNativeCircleMoserClockBump t)
  have hg : ContMDiff IR (IR).tangent ∞ g := by
    change ContMDiff IR (ModelWithCorners.prod IR IR) ∞ g
    rw [←modelWithCornersSelf_prod]
    exact (contDiff_id.prodMk actualNativeCircleMoserClockBump.contDiff).contMDiff
  have h : ContMDiff (IR).tangent (IR).tangent ∞
      ((tangentBundleModelSpaceHomeomorph IR).symm : ModelProd ℝ ℝ→TangentBundle IR ℝ) :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm
  exact ⟨actualNativeCircleMoserClockBump,h.comp hg⟩

theorem actual_native_circle_moser_complete_flow_clock_ode
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε)
    (Φ : ActualNativeCompleteFlow (actualNativeCircleMoserSuspension φ Γ σ P t₀ h))
    (q : L) (hq : |(q.1.2:ℝ)|≤ε/4) :
    IsMIntegralCurve (I:=IR) (fun t => (Φ.eval (q,t)).2) actualNativeCircleMoserScalarClock.atPoint := by
  intro t
  let V := actualNativeCircleMoserSuspension φ Γ σ P t₀ h
  let p := Φ.eval (q,t)
  have hp : |(p.1.2:ℝ)|≤ε/4 := by
    rw [actual_native_circle_moser_complete_flow_preserves_moment φ Γ σ P t₀ h Φ q t]
    exact hq
  have hs : (p.1.2:ℝ)∈closedBall 0 (actualNativeCircleMoserMomentBump h.radius_pos).rIn := by
    change dist ((p.1.2:ℝ)) 0≤ε/4
    rwa [Real.dist_eq,sub_zero]
  have hw : actualNativeCircleMoserWeight h.radius_pos p=actualNativeCircleMoserClockBump p.2 := by
    rw [actualNativeCircleMoserWeight,(actualNativeCircleMoserMomentBump h.radius_pos).one_of_mem_closedBall hs,one_mul]
  have hD := native_actual_suspension_scalar_deriv V Φ Prod.snd actual_native_moser_spacetime_clock_smooth q t
  have hE : (show ℝ from mfderiv IP IR (Prod.snd : L→ℝ) p (V.atPoint p))=
      actualNativeCircleMoserScalarClock.atPoint p.2 := by
    rw [actual_native_moser_spacetime_clock_jet]
    change actualNativeCircleMoserWeight h.radius_pos p*1=actualNativeCircleMoserClockBump p.2
    rw [hw,mul_one]
  change HasDerivAt (fun t => (Φ.eval (q,t)).2)
    (show ℝ from mfderiv IP IR (Prod.snd : L→ℝ) p (V.atPoint p)) t at hD
  rw [hE] at hD
  have hD' : HasFDerivAt (fun t => (Φ.eval (q,t)).2)
      ((1 : ℝ→L[ℝ] ℝ).smulRight (actualNativeCircleMoserScalarClock.atPoint p.2)) t :=
    hD.hasFDerivAt
  exact hD'.hasMFDerivAt

theorem actual_native_circle_moser_complete_flow_clock_translation
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε)
    (Φ : ActualNativeCompleteFlow (actualNativeCircleMoserSuspension φ Γ σ P t₀ h))
    (q : L) (hq : |(q.1.2:ℝ)|≤ε/4) (hqT : q.2∈Ioo (-1/4:ℝ) (5/4))
    (s : ℝ) (hs : q.2+s∈Ioo (-1/4:ℝ) (5/4)) :
    (Φ.eval (q,s)).2=q.2+s := by
  let a := -1/4-q.2
  let b := 5/4-q.2
  let ℓ := fun t : ℝ => q.2+t
  have hℓ : IsMIntegralCurveOn (I:=IR) ℓ actualNativeCircleMoserScalarClock.atPoint (Ioo a b) := by
    intro t ht
    have hPlateau : ℓ t∈closedBall (1/2:ℝ) actualNativeCircleMoserClockBump.rIn := by
      change dist (q.2+t) (1/2)≤3/4
      rw [Real.dist_eq,abs_le]
      have hlo : -1/4-q.2<t := ht.1
      have hhi : t<5/4-q.2 := ht.2
      exact ⟨by linarith,by linarith⟩
    have hX : (show ℝ from actualNativeCircleMoserScalarClock.atPoint (ℓ t))=1 :=
      actualNativeCircleMoserClockBump.one_of_mem_closedBall hPlateau
    have hD : HasFDerivAt ℓ (ContinuousLinearMap.id ℝ ℝ) t :=
      (hasFDerivAt_id t).const_add q.2
    have hi : (1 : ℝ→L[ℝ] ℝ).smulRight (1:ℝ)=ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro u
      change u*1=u
      exact mul_one u
    have he : (1 : ℝ→L[ℝ] ℝ).smulRight
        (show ℝ from actualNativeCircleMoserScalarClock.atPoint (ℓ t))=ContinuousLinearMap.id ℝ ℝ :=
      (congrArg (fun z : ℝ => (1 : ℝ→L[ℝ] ℝ).smulRight z) hX).trans hi
    exact he.symm ▸ hD.hasMFDerivAt.hasMFDerivWithinAt
  have hODE := (actual_native_circle_moser_complete_flow_clock_ode φ Γ σ P t₀ h Φ q hq).isMIntegralCurveOn (Ioo a b)
  have hZ : (Φ.eval (q,0)).2=ℓ 0 := by rw [Φ.zero]; simp [ℓ]
  have h0 : (0:ℝ)∈Ioo a b := ⟨by dsimp [a]; linarith [hqT.1],by dsimp [b]; linarith [hqT.2]⟩
  exact actual_native_flow_eq_on_interval actualNativeCircleMoserScalarClock
    (fun t => (Φ.eval (q,t)).2) ℓ a b 0 h0 hODE hℓ hZ
      ⟨by dsimp [a]; linarith [hs.1],by dsimp [b]; linarith [hs.2]⟩

variable [FiniteDimensional ℝ F] [CompactSpace Z] [T2Space Z]

/-- The actual suspended field has a genuine jointly smooth
complete flow on the whole noncompact native cylinder and clock. -/
theorem exists_actual_circle_moser_suspension_complete_flow
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε) :
    let V := actualNativeCircleMoserSuspension φ Γ σ P t₀ h
    ∃ Φ : ActualNativeCompleteFlow V, ContMDiff (ModelWithCorners.prod IP IR) IP ∞ Φ.eval := by
  dsimp only
  exact actual_native_smooth_compactly_supported_complete_flow _ 
    (actual_native_circle_moser_suspension_compact φ Γ σ P t₀ h)

#print axioms actual_native_moser_spacetime_moment_jet
#print axioms actual_native_moser_spacetime_clock_jet
#print axioms actual_native_circle_moser_complete_flow_preserves_moment
#print axioms actual_native_circle_moser_complete_flow_clock_ode
#print axioms actual_native_circle_moser_complete_flow_clock_translation
#print axioms exists_actual_circle_moser_suspension_complete_flow
end CannasHarness.Smooth.Ch30ActualCircleCoupling
