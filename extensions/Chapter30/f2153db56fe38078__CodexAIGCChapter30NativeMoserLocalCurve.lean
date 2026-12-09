import CannasHarness.CodexAIGCChapter30NativeMoserSmooth
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Analysis.Convex.PathConnected

/-! Genuine local integral-curve existence and uniqueness for the
actual nonautonomous Moser section on the open nondegeneracy locus.
The local solution germs are not yet organized into a smooth flow. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxSynthPendingDepth 6

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Function Module ContinuousAlternatingMap
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30CartanPrincipal

namespace CannasHarness.Smooth.Ch30NativeMoser

section Curve

variable {H M : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace M] [ChartedSpace H M]

local notation "IH" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,H))
local notation "IT" => (ModelWithCorners.tangent 𝓘(ℝ,H))
local notation "IRT" => (ModelWithCorners.tangent 𝓘(ℝ,ℝ))
local notation "IPT" => (ModelWithCorners.tangent
      (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,H)))

/-- The genuine nonautonomous time-dependent ODE on the actual manifold,
defined as a local solution at physical time s. -/
def nativeMoserLocalCurveAt (A B : Form H M 2) (η : Form H M 1)
    (ζ : ℝ → M) (s : ℝ) : Prop :=
  ∀ᶠ t in 𝓝 s, HasMFDerivAt IR IH ζ t
    ((1 : ℝ →L[ℝ] ℝ).smulRight (nativeMoserJointSection A B η (t,ζ t)).2)

/-- The genuine time-augmented autonomous field, with actual time speed one. -/
def nativeMoserAutonomous (A B : Form H M 2) (η : Form H M 1) (q : ℝ × M) :
    TangentSpace IP q :=
  (equivTangentBundleProd IR ℝ IH M).symm
    (⟨q.1,(1:ℝ)⟩,nativeMoserJointSection A B η q) |>.2

private theorem moserTimeUnit_smooth :
    ContMDiff IR IRT ∞ (fun t : ℝ => (⟨t,(1:ℝ)⟩ : TangentBundle IR ℝ)) := by
  intro t
  apply Bundle.contMDiffAt_totalSpace.mpr
  constructor
  · exact contMDiffAt_id
  · let z : ℝ → TangentBundle IR ℝ := fun u => ⟨u,(1:ℝ)⟩
    have ht : (fun u : ℝ => (trivializationAt ℝ (TangentSpace IR) t (z u)).2) =
        (fun _ : ℝ => (1:ℝ)) := by
      funext u
      rw [trivializationAt_model_space_apply]
    change ContMDiffAt IR IR ∞ (fun u : ℝ => (trivializationAt ℝ (TangentSpace IR) t (z u)).2) t
    rw [ht]
    exact contMDiffAt_const

variable [IsManifold 𝓘(ℝ,H) ∞ M] [FiniteDimensional ℝ H]

/-- The autonomous vector field is smooth in the true product tangent
bundle near any point of the actual open nondegenerate locus. -/
theorem nativeMoserAutonomous_contMDiffAt (A B : Form H M 2) (η : Form H M 1)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth)
    {q : ℝ × M} (hq : q ∈ nativeMoserRegularDomain A B) :
    ContMDiffAt IP IPT ∞
      (fun x => (⟨x,nativeMoserAutonomous A B η x⟩ : TangentBundle IP (ℝ × M))) q := by
  let U := fun r : ℝ => (⟨r,(1:ℝ)⟩ : TangentBundle IR ℝ)
  let K := (equivTangentBundleProd IR ℝ IH M).symm
  have h₁ : ContMDiffAt IP IRT ∞ (fun x : ℝ × M => U x.1) q :=
    (moserTimeUnit_smooth q.1).comp q contMDiffAt_fst
  have h₂ : ContMDiffAt IP IT ∞ (nativeMoserJointSection A B η) q :=
    nativeMoserJointSection_contMDiffAt A B η hA hB hη hq
  have hK : ContMDiff (ModelWithCorners.prod IRT IT) IPT ∞ K :=
    contMDiff_equivTangentBundleProd_symm
  have h := (hK _).comp q (h₁.prodMk h₂)
  exact h

/-- Local existence for the actual time-augmented equation, not an
assumed curve, on the same product manifold as the interpolated forms. -/
theorem nativeMoserAutonomous_exists (A B : Form H M 2) (η : Form H M 1)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth)
    {q : ℝ × M} (hq : q ∈ nativeMoserRegularDomain A B) (t₀ : ℝ) :
    ∃ γ : ℝ → ℝ × M, γ t₀ = q ∧ IsMIntegralCurveAt γ (nativeMoserAutonomous A B η) t₀ := by
  letI : CompleteSpace H := FiniteDimensional.complete ℝ H
  exact exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless t₀
    ((nativeMoserAutonomous_contMDiffAt A B η hA hB hη hq).of_le (by simp))

/-- Uniqueness of the genuine local autonomous solution as a germ. -/
theorem nativeMoserAutonomous_unique (A B : Form H M 2) (η : Form H M 1)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth)
    {t₀ : ℝ} {γ γ' : ℝ → ℝ × M}
    (hq : γ t₀ ∈ nativeMoserRegularDomain A B)
    (hγ : IsMIntegralCurveAt γ (nativeMoserAutonomous A B η) t₀)
    (hγ' : IsMIntegralCurveAt γ' (nativeMoserAutonomous A B η) t₀)
    (he : γ t₀ = γ' t₀) :
    γ =ᶠ[𝓝 t₀] γ' :=
  isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
    ((nativeMoserAutonomous_contMDiffAt A B η hA hB hη hq).of_le (by simp)) hγ hγ' he

omit [IsManifold 𝓘(ℝ,H) ∞ M] [FiniteDimensional ℝ H] in
private theorem moserCurve_timeDeriv (A B : Form H M 2) (η : Form H M 1)
    {γ : ℝ → ℝ × M} {t : ℝ}
    (h : HasMFDerivAt IR IP γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (nativeMoserAutonomous A B η (γ t)))) :
    HasDerivAt (fun u => (γ u).1) 1 t := by
  have hF : HasMFDerivAt IP IR (@Prod.fst ℝ M) (γ t) (ContinuousLinearMap.fst ℝ ℝ H) := by
    have hf := (mdifferentiableAt_fst : MDifferentiableAt IP IR (@Prod.fst ℝ M) (γ t)).hasMFDerivAt
    rw [mfderiv_fst] at hf
    exact hf
  let V : ℝ × H := nativeMoserAutonomous A B η (γ t)
  let D : ℝ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ H).comp
    ((1 : ℝ →L[ℝ] ℝ).smulRight V)
  have hm : HasMFDerivAt IR IR (fun u => (γ u).1) t D := hF.comp t h
  have hf : HasFDerivAt (fun u => (γ u).1) D t := hm.hasFDerivAt
  have ht := hf.hasDerivAt
  change HasDerivAt (fun u => (γ u).1) ((1:ℝ) • (1:ℝ)) t at ht
  simpa only [one_smul] using ht

omit [IsManifold 𝓘(ℝ,H) ∞ M] [FiniteDimensional ℝ H] in
private theorem moserCurve_spaceDeriv (A B : Form H M 2) (η : Form H M 1)
    {γ : ℝ → ℝ × M} {t : ℝ}
    (h : HasMFDerivAt IR IP γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (nativeMoserAutonomous A B η (γ t)))) :
    HasMFDerivAt IR IH (fun u => (γ u).2) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (nativeMoserJointSection A B η (γ t)).2) := by
  have hS : HasMFDerivAt IP IH (@Prod.snd ℝ M) (γ t) (ContinuousLinearMap.snd ℝ ℝ H) := by
    have hs := (mdifferentiableAt_snd : MDifferentiableAt IP IH (@Prod.snd ℝ M) (γ t)).hasMFDerivAt
    rw [mfderiv_snd] at hs
    exact hs
  have ht := hS.comp t h
  exact ht

omit [IsManifold 𝓘(ℝ,H) ∞ M] [FiniteDimensional ℝ H] in
/-- The augmented time coordinate is literally the physical time
for a local integral curve started at physical time s. -/
theorem nativeMoserAutonomous_time (A B : Form H M 2) (η : Form H M 1)
    {s : ℝ} {γ : ℝ → ℝ × M}
    (hγ : IsMIntegralCurveAt γ (nativeMoserAutonomous A B η) s)
    (h₀ : (γ s).1 = s) :
    (fun t => (γ t).1) =ᶠ[𝓝 s] id := by
  have h' : ∀ᶠ t in 𝓝 s, HasDerivAt (fun u => (γ u).1) 1 t :=
    hγ.mono (fun _ h => moserCurve_timeDeriv A B η h)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp h'
  have hd : DifferentiableOn ℝ (fun t => (γ t).1) (Metric.ball s r) :=
    fun t ht => (h t ht).differentiableAt.differentiableWithinAt
  have he : Set.EqOn (deriv (fun t => (γ t).1)) (deriv (id : ℝ → ℝ)) (Metric.ball s r) := by
    intro t ht
    rw [(h t ht).deriv,(hasDerivAt_id t).deriv]
  have hEq := Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball s r).isPreconnected hd
    differentiableOn_id he (Metric.mem_ball_self hr) h₀
  exact Filter.eventually_of_mem (Metric.ball_mem_nhds _ hr) hEq

omit [IsManifold 𝓘(ℝ,H) ∞ M] [FiniteDimensional ℝ H] in
/-- Projecting the actual time-augmented trajectory recovers the true
nonautonomous Moser equation with the original time parameter. -/
theorem nativeMoserAutonomous_project_curve (A B : Form H M 2) (η : Form H M 1)
    {s : ℝ} {γ : ℝ → ℝ × M}
    (hγ : IsMIntegralCurveAt γ (nativeMoserAutonomous A B η) s)
    (h₀ : (γ s).1 = s) :
    nativeMoserLocalCurveAt A B η (fun t => (γ t).2) s := by
  have ht := nativeMoserAutonomous_time A B η hγ h₀
  filter_upwards [hγ, ht] with t hDer hTime
  have h := moserCurve_spaceDeriv A B η hDer
  have hp : γ t = (t,(γ t).2) := Prod.ext hTime rfl
  change HasMFDerivAt IR IH (fun u => (γ u).2) t
    ((1 : ℝ →L[ℝ] ℝ).smulRight (nativeMoserJointSection A B η (t,(γ t).2)).2)
  rw [← hp]
  exact h

omit [IsManifold 𝓘(ℝ,H) ∞ M] [FiniteDimensional ℝ H] in
/-- Conversely every actual nonautonomous solution gives an actual
integral curve for the product vector field, so ODE uniqueness descends. -/
theorem nativeMoserLocalCurve_lift (A B : Form H M 2) (η : Form H M 1)
    {s : ℝ} {ζ : ℝ → M} (hζ : nativeMoserLocalCurveAt A B η ζ s) :
    IsMIntegralCurveAt (fun t => (t,ζ t)) (nativeMoserAutonomous A B η) s := by
  filter_upwards [hζ] with t ht
  have hId : HasMFDerivAt IR IR (id : ℝ → ℝ) t (ContinuousLinearMap.id ℝ ℝ) :=
    (hasFDerivAt_id (𝕜 := ℝ) t).hasMFDerivAt
  let Y : H := (nativeMoserJointSection A B η (t,ζ t)).2
  have hY : HasMFDerivAt IR IH ζ t ((1 : ℝ →L[ℝ] ℝ).smulRight Y) := ht
  have h := hId.prodMk hY
  have hL : (ContinuousLinearMap.id ℝ ℝ).prod ((1 : ℝ →L[ℝ] ℝ).smulRight Y) =
      ((1 : ℝ →L[ℝ] ℝ).smulRight (nativeMoserAutonomous A B η (t,ζ t))) := by
    apply ContinuousLinearMap.ext
    intro a
    apply Prod.ext
    · change a = a * 1
      rw [mul_one]
    · rfl
  exact (congrArg (fun L : ℝ →L[ℝ] ℝ × H =>
    HasMFDerivAt IR IP (fun u => (u,ζ u)) t L) hL).mp h

/-- Actual existence and local uniqueness of the nonautonomous
Moser curve through its prescribed point and time. The solution also
remains in the honest nondegenerate locus as a germ. -/
theorem nativeMoserLocalCurve_exists_unique (A B : Form H M 2) (η : Form H M 1)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth)
    (s : ℝ) (p : M) (hp : (s,p) ∈ nativeMoserRegularDomain A B) :
    ∃ ζ : ℝ → M, ζ s = p ∧ nativeMoserLocalCurveAt A B η ζ s ∧
      (∀ᶠ t in 𝓝 s, (t,ζ t) ∈ nativeMoserRegularDomain A B) ∧
      ∀ ζ' : ℝ → M, ζ' s = p → nativeMoserLocalCurveAt A B η ζ' s → ζ =ᶠ[𝓝 s] ζ' := by
  obtain ⟨γ,hpγ,hγ⟩ := nativeMoserAutonomous_exists A B η hA hB hη hp s
  let ζ : ℝ → M := fun t => (γ t).2
  have htime : (γ s).1 = s := congrArg Prod.fst hpγ
  have hζp : ζ s = p := congrArg Prod.snd hpγ
  have hζ : nativeMoserLocalCurveAt A B η ζ s :=
    nativeMoserAutonomous_project_curve A B η hγ htime
  have hND : nativeMoserRegularDomain A B ∈ 𝓝 (γ s) :=
    (nativeMoserRegularDomain_isOpen A B hA hB).mem_nhds (hpγ.symm ▸ hp)
  have hh : ∀ᶠ t in 𝓝 s, γ t ∈ nativeMoserRegularDomain A B :=
    hγ.continuousAt.preimage_mem_nhds hND
  have hPair : ∀ᶠ t in 𝓝 s, (t,ζ t) ∈ nativeMoserRegularDomain A B := by
    filter_upwards [hh,nativeMoserAutonomous_time A B η hγ htime] with t ht hTime
    have he : γ t = (t,ζ t) := Prod.ext hTime rfl
    rwa [he] at ht
  refine ⟨ζ,hζp,hζ,hPair,?_⟩
  intro ζ' hζ'p hζ'
  have hLift := nativeMoserLocalCurve_lift A B η hζ'
  have hSame : γ s = (s,ζ' s) := hpγ.trans (congrArg (Prod.mk s) hζ'p).symm
  have he := nativeMoserAutonomous_unique A B η hA hB hη (hpγ.symm ▸ hp) hγ hLift hSame
  exact he.fun_comp Prod.snd

omit [IsManifold 𝓘(ℝ,H) ∞ M] [FiniteDimensional ℝ H] in
/-- A genuine local solution preserves any smooth scalar whose actual
differential annihilates its velocity near the initial time. -/
theorem nativeMoserLocalCurve_firstIntegral (A B : Form H M 2) (η : Form H M 1)
    {s : ℝ} {ζ : ℝ → M} (hζ : nativeMoserLocalCurveAt A B η ζ s)
    (f : M → ℝ) (hf : ContMDiff IH IR ∞ f)
    (hF : ∀ᶠ t in 𝓝 s,
      (mfderiv IH IR f (ζ t) : H →L[ℝ] ℝ)
        (nativeMoserJointSection A B η (t,ζ t)).2 = 0) :
    f ∘ ζ =ᶠ[𝓝 s] fun _ => f (ζ s) := by
  have hDer : ∀ᶠ t in 𝓝 s, HasDerivAt (f ∘ ζ) 0 t := by
    filter_upwards [hζ,hF] with t ht h0
    have hd := ((hf (ζ t)).mdifferentiableAt (by simp)).hasMFDerivAt
    let L : H →L[ℝ] ℝ := mfderiv IH IR f (ζ t)
    let V : H := (nativeMoserJointSection A B η (t,ζ t)).2
    let D : ℝ →L[ℝ] ℝ := L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight V)
    have hm : HasMFDerivAt IR IR (f ∘ ζ) t D := hd.comp t ht
    have hF' : HasFDerivAt (f ∘ ζ) D t := hm.hasFDerivAt
    have h := hF'.hasDerivAt
    have hV : L V = 0 := h0
    change HasDerivAt (f ∘ ζ) (L ((1:ℝ) • V)) t at h
    simpa only [one_smul,hV] using h
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp hDer
  have hd : DifferentiableOn ℝ (f ∘ ζ) (Metric.ball s r) :=
    fun t ht => (h t ht).differentiableAt.differentiableWithinAt
  have he : Set.EqOn (deriv (f ∘ ζ)) (deriv (fun _ : ℝ => f (ζ s))) (Metric.ball s r) := by
    intro t ht
    rw [(h t ht).deriv,(hasDerivAt_const t (f (ζ s))).deriv]
  have hEq := Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball s r).isPreconnected hd
    (differentiableOn_const (f (ζ s))) he (Metric.mem_ball_self hr) rfl
  exact Filter.eventually_of_mem (Metric.ball_mem_nhds _ hr) hEq

end Curve

section Strip

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ,E) ∞ Z]

local instance localFlowMoserCylinderCharts : ChartedSpace (E × ℝ) (Z × ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd E ℝ) (Z × ℝ))

local instance localFlowMoserCylinderManifold : IsManifold 𝓘(ℝ,E × ℝ) ∞ (Z × ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ)) Z ℝ

variable (ε : ℝ) [FiniteDimensional ℝ E]
local notation "S" => NativeMoserStripType (Z := Z) ε
local notation "V" => E × ℝ

/-- Genuine existence and uniqueness as a local germ for the canonical
relative-primitive Moser equation, through every nondegenerate point
at every time in the closed comparison interval, including its endpoints. -/
theorem nativeStripMoserLocalCurve_exists_unique (A B : Form V S 2)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hΔ : (B-A).IsSmooth)
    (hND : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ p : S,
      nondegenerateTensor (show NativeAlt V 2 from nativeAffineTwoForms A B s p))
    (s : Set.Icc (0:ℝ) 1) (p : S) :
    ∃ ζ : ℝ → S, ζ s.val = p ∧
      nativeMoserLocalCurveAt A B (nativeStripRelativePrimitive ε (B-A)) ζ s.val ∧
      (∀ᶠ t in 𝓝 s.val, (t,ζ t) ∈ nativeMoserRegularDomain A B) ∧
      ∀ ζ' : ℝ → S, ζ' s.val = p →
        nativeMoserLocalCurveAt A B (nativeStripRelativePrimitive ε (B-A)) ζ' s.val →
        ζ =ᶠ[𝓝 s.val] ζ' :=
  nativeMoserLocalCurve_exists_unique A B _ hA hB
    (nativeStripRelativePrimitive_smooth ε _ hΔ) s.val p (hND s.val s.property p)

/-- At interior comparison times, the moment coordinate is constant
along every genuine local solution with the endpoint moment identities.
This is actual conservation along a trajectory, not just the
pointwise statement about the vector field. -/
theorem nativeStripMoserLocalCurve_preserves_moment (a : NativeCircleAction E Z) (A B : Form V S 2)
    (hΔ : (B-A).IsSmooth)
    (hD : (nativeMoserStripAction ε a).Horizontal (B-A))
    (hA : ∀ (p : S) (v : V), Form.eval₂ A p (nativeStripMoserPeriodOneGenerator ε a p) v = v.2)
    (hB : ∀ (p : S) (v : V), Form.eval₂ B p (nativeStripMoserPeriodOneGenerator ε a p) v = v.2)
    (hND : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ p : S,
      nondegenerateTensor (show NativeAlt V 2 from nativeAffineTwoForms A B s p))
    {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) {ζ : ℝ → S}
    (hζ : nativeMoserLocalCurveAt A B (nativeStripRelativePrimitive ε (B-A)) ζ s) :
    nativeStripMoserMoment ε ∘ ζ =ᶠ[𝓝 s] fun _ => nativeStripMoserMoment ε (ζ s) := by
  apply nativeMoserLocalCurve_firstIntegral A B _ hζ _
    (nativeStripMoserMoment_smooth ε)
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  let t' : Set.Icc (0:ℝ) 1 := ⟨t,Ioo_subset_Icc_self ht⟩
  have he := nativeStripMoserJointSection_eq_pointwise ε A B hND t' (ζ t)
  change (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,ℝ) (nativeStripMoserMoment ε) (ζ t) : V →L[ℝ] ℝ)
    (nativeMoserJointSection A B (nativeStripRelativePrimitive ε (B-A)) (t'.val,ζ t)).2 = 0
  rw [he]
  exact nativeStripMoserVector_levelTangent ε a A B hΔ hD hA hB hND t' (ζ t)

end Strip
end CannasHarness.Smooth.Ch30NativeMoser
