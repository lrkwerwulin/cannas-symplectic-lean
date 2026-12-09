import CannasHarness.CodexAIGCChapter30NativeMoserLocalFlowOverlap

/-! Actual continuous local Moser families with a varying starting phase
(time, point), and a common elapsed time for a compact set of
nondegenerate phases. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxSynthPendingDepth 6

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Function Module ContinuousAlternatingMap
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeConnectionComparison

namespace CannasHarness.Smooth.Ch30NativeMoser

section General

variable {H M : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace M] [ChartedSpace H M]

local notation "IH" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,H))
local notation "IA" => 𝓘(ℝ,ℝ × H)
local notation "IAT" => (ModelWithCorners.tangent 𝓘(ℝ,ℝ × H))

/-- A real nearby-start continuous Moser family. The input (q, d)
is a phase q=(initial physical time, initial point) and an elapsed
time d. The actual equation is asserted in absolute physical time. -/
structure NativeMoserRelativePatch (A B : Form H M 2) (η : Form H M 1) where
  source : Set (ℝ × M)
  radius : ℝ
  eval : (ℝ × M) × ℝ → M
  open_source : IsOpen source
  radius_pos : 0 < radius
  continuous_eval : ContinuousOn eval (source ×ˢ Metric.ball 0 radius)
  initial_value : ∀ q ∈ source, eval (q,0) = q.2
  solves : ∀ q ∈ source,
    NativeMoserSolvedOn A B η (fun t => eval (q,t-q.1)) (Metric.ball q.1 radius)

namespace NativeMoserRelativePatch

variable {A B : Form H M 2} {η : Form H M 1}

/-- The same genuine trajectory is usable on a smaller open time ball
at the same physical starting time. -/
theorem solves_at_le (P : NativeMoserRelativePatch A B η) {q : ℝ × M} (hq : q ∈ P.source)
    {d : ℝ} (hd : d ≤ P.radius) :
    NativeMoserSolvedOn A B η (fun t => P.eval (q,t-q.1)) (Metric.ball q.1 d) :=
  (P.solves q hq).mono (Metric.ball_subset_ball hd)

end NativeMoserRelativePatch

private theorem relFlowSmooth_modelEq {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] [CS : ChartedSpace E X]
    (I K : ModelWithCorners ℝ E E) (h : I = K)
    [hI : IsManifold I 1 X] [hK : IsManifold K 1 X] (v : X → E) (x : X) :
    ContMDiffAt I (ModelWithCorners.tangent I) 1
        (fun q => (⟨q,v q⟩ : TangentBundle I X)) x ↔
      ContMDiffAt K (ModelWithCorners.tangent K) 1
        (fun q => (⟨q,v q⟩ : TangentBundle K X)) x := by
  subst K
  rfl

local instance relMoserProdChart : ChartedSpace (ℝ × H) (ℝ × M) :=
  inferInstanceAs (ChartedSpace (ModelProd ℝ H) (ℝ × M))

private theorem relMoserProjections (A B : Form H M 2) (η : Form H M 1)
    {γ : ℝ → ℝ × M} {t : ℝ}
    (h : HasMFDerivAt IR IP γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (nativeMoserAutonomous A B η (γ t)))) :
    HasDerivAt (fun u => (γ u).1) 1 t ∧
      HasMFDerivAt IR IH (fun u => (γ u).2) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (nativeMoserJointSection A B η (γ t)).2) := by
  have hF : HasMFDerivAt IP IR (@Prod.fst ℝ M) (γ t) (ContinuousLinearMap.fst ℝ ℝ H) := by
    have hf := (mdifferentiableAt_fst : MDifferentiableAt IP IR (@Prod.fst ℝ M) (γ t)).hasMFDerivAt
    rw [mfderiv_fst] at hf
    exact hf
  have hS : HasMFDerivAt IP IH (@Prod.snd ℝ M) (γ t) (ContinuousLinearMap.snd ℝ ℝ H) := by
    have hs := (mdifferentiableAt_snd : MDifferentiableAt IP IH (@Prod.snd ℝ M) (γ t)).hasMFDerivAt
    rw [mfderiv_snd] at hs
    exact hs
  let V : ℝ × H := nativeMoserAutonomous A B η (γ t)
  let D : ℝ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ H).comp
    ((1 : ℝ →L[ℝ] ℝ).smulRight V)
  have hm : HasMFDerivAt IR IR (fun u => (γ u).1) t D := hF.comp t h
  have hf : HasFDerivAt (fun u => (γ u).1) D t := hm.hasFDerivAt
  have ht := hf.hasDerivAt
  change HasDerivAt (fun u => (γ u).1) ((1:ℝ) • (1:ℝ)) t at ht
  exact ⟨by simpa only [one_smul] using ht,hS.comp t h⟩

variable [IsManifold 𝓘(ℝ,H) ∞ M] [FiniteDimensional ℝ H]

local instance relMoserNativeProdManifold :
    IsManifold (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,H)) 1 (ℝ × M) := by
  letI : IsManifold 𝓘(ℝ,H) 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact IsManifold.prod (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,H)) ℝ M

local instance relMoserProdManifold : IsManifold 𝓘(ℝ,ℝ × H) 1 (ℝ × M) := by
  rw [modelWithCornersSelf_prod]
  exact relMoserNativeProdManifold

/-- A genuine continuous family around a given nondegenerate phase,
with an open set of both initial times and initial points. -/
theorem nativeMoserRelativePatch_exists (A B : Form H M 2) (η : Form H M 1)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth)
    (q₀ : ℝ × M) (hq₀ : q₀ ∈ nativeMoserRegularDomain A B) :
    ∃ P : NativeMoserRelativePatch A B η, q₀ ∈ P.source := by
  letI : CompleteSpace H := FiniteDimensional.complete ℝ H
  let v : ∀ q : ℝ × M, TangentSpace IA q := nativeMoserAutonomous A B η
  have hv : ContMDiffAt IA IAT 1 (fun q => (⟨q,v q⟩ : TangentBundle IA (ℝ × M))) q₀ := by
    have hm : IA = IP := modelWithCornersSelf_prod
    have heq := relFlowSmooth_modelEq (E := ℝ × H) (X := ℝ × M)
      (CS := relMoserProdChart) IP IA hm.symm
      (hI := relMoserNativeProdManifold) (hK := relMoserProdManifold)
      (fun q => (show ℝ × H from v q)) q₀
    exact heq.mp ((nativeMoserAutonomous_contMDiffAt A B η hA hB hη hq₀).of_le (by simp))
  obtain ⟨U,r,F,hU,hq,hr,hFc,hFcurve,hFdomain⟩ :=
    nativeManifoldActualContinuousLocalFlow v q₀ 0 hv
      (nativeMoserRegularDomain A B) (nativeMoserRegularDomain_isOpen A B hA hB) hq₀
  let J := Metric.ball (0:ℝ) r
  let Φ : (ℝ × M) × ℝ → M := fun a => (F a).2
  refine ⟨⟨U,r,Φ,hU,hr,hFc.snd,fun q h => congrArg Prod.snd ((hFcurve q h).1),?_⟩,hq⟩
  intro q hqU
  let γ : ℝ → ℝ × M := fun u => F (q,u)
  have hi : γ 0 = q := (hFcurve q hqU).1
  have hJ : IsOpen J := Metric.isOpen_ball
  have h0J : 0 ∈ J := Metric.mem_ball_self hr
  have hc (u : ℝ) (hu : u ∈ J) : HasMFDerivAt IR IP γ u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (nativeMoserAutonomous A B η (γ u))) := by
    have h := ((hFcurve q hqU).2 u hu).hasMFDerivAt (hJ.mem_nhds hu)
    rw [modelWithCornersSelf_prod] at h
    exact h
  have htime (u : ℝ) (hu : u ∈ J) : HasDerivAt (fun v => (γ v).1) 1 u :=
    (relMoserProjections A B η (hc u hu)).1
  have hshift_d (u : ℝ) : HasDerivAt (fun v : ℝ => q.1+v) 1 u :=
    (hasDerivAt_id u).const_add q.1
  have hd : DifferentiableOn ℝ (fun u => (γ u).1) J :=
    fun u hu => (htime u hu).differentiableAt.differentiableWithinAt
  have hd' : DifferentiableOn ℝ (fun u => q.1+u) J :=
    fun u _ => (hshift_d u).differentiableAt.differentiableWithinAt
  have he : EqOn (deriv (fun u => (γ u).1)) (deriv (fun u => q.1+u)) J := by
    intro u hu
    rw [(htime u hu).deriv,(hshift_d u).deriv]
  have hEq := hJ.eqOn_of_deriv_eq (convex_ball (0:ℝ) r).isPreconnected hd hd'
    he h0J (by simpa only [add_zero] using congrArg Prod.fst hi)
  intro t ht
  let u : ℝ := t-q.1
  have hu : u ∈ J := by
    change dist u 0 < r
    change dist t q.1 < r at ht
    simpa only [Real.dist_eq,sub_zero,u] using ht
  have huTime : (γ u).1 = t := by
    change (γ (t-q.1)).1 = t
    have h := hEq hu
    change (γ (t-q.1)).1 = q.1+(t-q.1) at h
    linarith only [h]
  have hPair : γ u = (t,Φ (q,u)) := Prod.ext huTime rfl
  have hS := (relMoserProjections A B η (hc u hu)).2
  have hτ : HasMFDerivAt IR IR (fun w : ℝ => w-q.1) t (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (𝕜 := ℝ) t).sub_const q.1).hasMFDerivAt
  let L : ℝ →L[ℝ] H := (1 : ℝ →L[ℝ] ℝ).smulRight
    (nativeMoserJointSection A B η (γ u)).2
  let L' : ℝ →L[ℝ] H := (1 : ℝ →L[ℝ] ℝ).smulRight
    (nativeMoserJointSection A B η (t,Φ (q,u))).2
  have hD : HasMFDerivAt IR IH (fun u => (γ u).2) u L := hS
  have hdq := hD.comp t hτ
  have hL : L.comp (ContinuousLinearMap.id ℝ ℝ) = L' := by
    rw [ContinuousLinearMap.comp_id]
    unfold L L'
    rw [hPair]
  refine ⟨(congrArg (fun K : ℝ →L[ℝ] H =>
    HasMFDerivAt IR IH (fun u => Φ (q,u-q.1)) t K) hL).mp hdq,?_⟩
  have hqgood := hFdomain (show (q,u) ∈ U ×ˢ J from ⟨hqU,hu⟩)
  change γ u ∈ nativeMoserRegularDomain A B at hqgood
  rwa [hPair] at hqgood

/-- An actual finite cover by nearby-start continuous families gives
one positive elapsed-time radius for every initial phase of a compact
set of nondegenerate phases. The chosen family depends on the phase. -/
theorem nativeMoserRelativePatch_compact_uniform (A B : Form H M 2) (η : Form H M 1)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth)
    (K : Set (ℝ × M)) (hK : IsCompact K) (hND : K ⊆ nativeMoserRegularDomain A B) :
    ∃ d > (0:ℝ), ∀ q ∈ K, ∃ P : NativeMoserRelativePatch A B η,
      q ∈ P.source ∧ d ≤ P.radius := by
  classical
  have hex (q : K) : ∃ P : NativeMoserRelativePatch A B η, q.val ∈ P.source :=
    nativeMoserRelativePatch_exists A B η hA hB hη q.val (hND q.property)
  choose P hP using hex
  have hcover : K ⊆ ⋃ q : K, (P q).source := by
    intro q hq
    exact mem_iUnion.mpr ⟨⟨q,hq⟩,hP ⟨q,hq⟩⟩
  obtain ⟨f,hf⟩ := hK.elim_finite_subcover (fun q : K => (P q).source)
    (fun q => (P q).open_source) hcover
  have chooses (q : ℝ × M) (hq : q ∈ K) : ∃ u ∈ f, q ∈ (P u).source := by
    obtain ⟨u,hu⟩ := mem_iUnion.mp (hf hq)
    obtain ⟨huf,hqu⟩ := mem_iUnion.mp hu
    exact ⟨u,huf,hqu⟩
  by_cases hn : f.Nonempty
  · let d := f.inf' hn (fun q => (P q).radius)
    have hd : 0 < d := (Finset.lt_inf'_iff hn).mpr (fun q _ => (P q).radius_pos)
    refine ⟨d,hd,?_⟩
    intro q hq
    obtain ⟨u,hu,hxu⟩ := chooses q hq
    exact ⟨P u,hxu,Finset.inf'_le (fun q => (P q).radius) hu⟩
  · refine ⟨1,zero_lt_one,?_⟩
    intro q hq
    obtain ⟨u,hu,_⟩ := chooses q hq
    exact False.elim (hn ⟨u,hu⟩)

end General

section Strip

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ,E) ∞ Z]

local instance compactTimeMoserCylinderChart : ChartedSpace (E × ℝ) (Z × ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd E ℝ) (Z × ℝ))

local instance compactTimeMoserCylinderManifold : IsManifold 𝓘(ℝ,E × ℝ) ∞ (Z × ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ)) Z ℝ

variable (ε : ℝ)
local notation "S" => NativeMoserStripType (Z := Z) ε
local notation "V" => E × ℝ

/-- The actual fixed coordinate level in the open strip. -/
def nativeMoserCompactLevel (x : ℝ) : Set S :=
  {p | nativeStripMoserMoment ε p = x}

omit [ChartedSpace E Z] [IsManifold 𝓘(ℝ,E) ∞ Z] in
/-- A literal fixed interior second-coordinate level is compact if
the actual central manifold is compact. No compactness of the whole
open strip is assumed or asserted. -/
theorem nativeMoserCompactLevel_isCompact [CompactSpace Z] (x : ℝ) (hx : |x| < ε) :
    IsCompact (nativeMoserCompactLevel (Z := Z) ε x) := by
  let j : Z → S := fun z => ⟨(z,x),hx⟩
  have hj : Continuous j := (continuous_id.prodMk continuous_const).subtype_mk _
  have he : Set.range j = nativeMoserCompactLevel (Z := Z) ε x := by
    ext p; constructor
    · rintro ⟨z,rfl⟩
      rfl
    · intro hp
      refine ⟨p.val.1,Subtype.ext ?_⟩
      exact Prod.ext rfl hp.symm
  rw [← he]
  exact isCompact_range hj

variable [FiniteDimensional ℝ E] [CompactSpace Z]

/-- The closed comparison interval times a literal fixed level admits
a common positive elapsed time, by compactness of precisely that phase set. -/
theorem nativeStripMoserCompactLevel_uniform (A B : Form V S 2)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hΔ : (B-A).IsSmooth)
    (hND : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ p : S,
      nondegenerateTensor (show NativeAlt V 2 from nativeAffineTwoForms A B s p))
    (x : ℝ) (hx : |x| < ε) :
    ∃ d > (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ p ∈ nativeMoserCompactLevel ε x,
      ∃ P : NativeMoserRelativePatch A B (nativeStripRelativePrimitive ε (B-A)),
        (s,p) ∈ P.source ∧ d ≤ P.radius := by
  let K := Set.Icc (0:ℝ) 1 ×ˢ nativeMoserCompactLevel (Z := Z) ε x
  have hK : IsCompact K := isCompact_Icc.prod (nativeMoserCompactLevel_isCompact ε x hx)
  obtain ⟨d,hd,h⟩ := nativeMoserRelativePatch_compact_uniform A B _
    hA hB (nativeStripRelativePrimitive_smooth ε _ hΔ) K hK
    (fun q hq => hND q.1 hq.1 q.2)
  exact ⟨d,hd,fun s hs p hp => h (s,p) ⟨hs,hp⟩⟩

end Strip
section Strip

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ,E) ∞ Z]

local instance compactContMoserCylinderChart : ChartedSpace (E × ℝ) (Z × ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd E ℝ) (Z × ℝ))

local instance compactContMoserCylinderManifold : IsManifold 𝓘(ℝ,E × ℝ) ∞ (Z × ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ)) Z ℝ

variable (ε : ℝ) [FiniteDimensional ℝ E]
local notation "S" => NativeMoserStripType (Z := Z) ε
local notation "V" => E × ℝ
local notation "IC" => 𝓘(ℝ,E × ℝ)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The actual solved vector annihilates dx at every nondegenerate
real time, not only at times in the central closed interval. -/
theorem nativeStripMoserJointLevelTangent (a : NativeCircleAction E Z) (A B : Form V S 2)
    (hΔ : (B-A).IsSmooth) (hD : (nativeMoserStripAction ε a).Horizontal (B-A))
    (hA : ∀ (p : S) (v : V), Form.eval₂ A p (nativeStripMoserPeriodOneGenerator ε a p) v = v.2)
    (hB : ∀ (p : S) (v : V), Form.eval₂ B p (nativeStripMoserPeriodOneGenerator ε a p) v = v.2)
    {s : ℝ} {p : S} (hq : (s,p) ∈ nativeMoserRegularDomain A B) :
    (mfderiv IC IR (nativeStripMoserMoment ε) p : V →L[ℝ] ℝ)
      (nativeMoserJointSection A B (nativeStripRelativePrimitive ε (B-A)) (s,p)).2 = 0 := by
  let X : V := nativeStripMoserPeriodOneGenerator ε a p
  let Y : V := (nativeMoserJointSection A B (nativeStripRelativePrimitive ε (B-A)) (s,p)).2
  let T : NativeAlt V 2 := nativeAffineTwoForms A B s p
  let η : NativeAlt V 1 := nativeStripRelativePrimitive ε (B-A) p
  have hND : nondegenerateTensor T := hq
  rw [nativeStripMoserMoment_deriv]
  have hTX : T ![X,Y] = Y.2 := by
    change (1-s) * Form.eval₂ A p X Y + s * Form.eval₂ B p X Y = Y.2
    rw [hA,hB]
    ring
  have hη : η ![X] = 0 := by
    have hr := nativeStripRelativePrimitive_horizontal ε a (B-A) hΔ hD
      p ![(nativeMoserStripAction ε a).generator p] 0 rfl
    have hX : X = (2*Real.pi : ℝ) • (nativeMoserStripAction ε a).generator p :=
      nativeStripMoserPeriodOneGenerator_eq ε a p
    change η ![(nativeMoserStripAction ε a).generator p] = 0 at hr
    rw [hX,← nativeOneCovector_apply,_root_.map_smul,nativeOneCovector_apply,hr,smul_zero]
  have he : T ![Y,X] = -η ![X] := nativeMoserTensorInverse_equation T hND η X
  rw [hη,neg_zero] at he
  have hr := alternatingTwo_flip T X Y
  rw [hTX,he] at hr
  change Y.2 = 0
  linarith only [hr]

/-- A genuine solution cannot leave its literal moment level on a
connected real open time interval, including intervals that cross an
endpoint of the closed comparison interval. -/
theorem nativeStripMoserSolvedOn_preserves_level (a : NativeCircleAction E Z) (A B : Form V S 2)
    (hΔ : (B-A).IsSmooth) (hD : (nativeMoserStripAction ε a).Horizontal (B-A))
    (hA : ∀ (p : S) (v : V), Form.eval₂ A p (nativeStripMoserPeriodOneGenerator ε a p) v = v.2)
    (hB : ∀ (p : S) (v : V), Form.eval₂ B p (nativeStripMoserPeriodOneGenerator ε a p) v = v.2)
    {J : Set ℝ} (hJ : IsOpen J) (hConn : IsPreconnected J) {ζ : ℝ → S}
    (hζ : NativeMoserSolvedOn A B (nativeStripRelativePrimitive ε (B-A)) ζ J)
    {t s : ℝ} (ht : t ∈ J) (hs : s ∈ J) :
    nativeStripMoserMoment ε (ζ t) = nativeStripMoserMoment ε (ζ s) := by
  let f : S → ℝ := nativeStripMoserMoment ε
  have hf : ContMDiff IC IR ∞ f := nativeStripMoserMoment_smooth ε
  have hDer (u : ℝ) (hu : u ∈ J) : HasDerivAt (f ∘ ζ) 0 u := by
    have hd := ((hf (ζ u)).mdifferentiableAt (by simp)).hasMFDerivAt
    let L : V →L[ℝ] ℝ := mfderiv IC IR f (ζ u)
    let Y : V := (nativeMoserJointSection A B (nativeStripRelativePrimitive ε (B-A)) (u,ζ u)).2
    let D : ℝ →L[ℝ] ℝ := L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight Y)
    have hm : HasMFDerivAt IR IR (f ∘ ζ) u D := hd.comp u (hζ u hu).1
    have hF' : HasFDerivAt (f ∘ ζ) D u := hm.hasFDerivAt
    have h := hF'.hasDerivAt
    have hV : L Y = 0 := nativeStripMoserJointLevelTangent ε a A B hΔ hD hA hB (hζ u hu).2
    change HasDerivAt (f ∘ ζ) (L ((1:ℝ) • Y)) u at h
    simpa only [one_smul,hV] using h
  have hd : DifferentiableOn ℝ (f ∘ ζ) J :=
    fun u hu => (hDer u hu).differentiableAt.differentiableWithinAt
  have hz : EqOn (deriv (f ∘ ζ)) (0 : ℝ → ℝ) J := fun u hu => (hDer u hu).deriv
  exact hJ.is_const_of_deriv_eq_zero hConn hd hz ht hs

variable [CompactSpace Z] [T2Space Z]

/-- With compact central level and true moment contraction identities,
every initial point at time zero has a genuine solution through the
entire comparison interval, fixed in its actual moment coordinate.
The proof finitely glues short solutions using one compact-level time
radius. This is per-trajectory existence, not smooth or even asserted
joint dependence of the continuation on the initial point. -/
theorem nativeStripMoser_continuation_Icc (a : NativeCircleAction E Z) (A B : Form V S 2)
    (hAsm : A.IsSmooth) (hBsm : B.IsSmooth)
    (hΔ : (B-A).IsSmooth) (hD : (nativeMoserStripAction ε a).Horizontal (B-A))
    (hA : ∀ (p : S) (v : V), Form.eval₂ A p (nativeStripMoserPeriodOneGenerator ε a p) v = v.2)
    (hB : ∀ (p : S) (v : V), Form.eval₂ B p (nativeStripMoserPeriodOneGenerator ε a p) v = v.2)
    (hND : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ p : S,
      nondegenerateTensor (show NativeAlt V 2 from nativeAffineTwoForms A B s p))
    (p : S) :
    ∃ (J : Set ℝ) (ζ : ℝ → S), IsOpen J ∧ IsPreconnected J ∧ Set.Icc (0:ℝ) 1 ⊆ J ∧
      ζ 0 = p ∧ NativeMoserSolvedOn A B (nativeStripRelativePrimitive ε (B-A)) ζ J ∧
      ∀ t ∈ J, nativeStripMoserMoment ε (ζ t) = nativeStripMoserMoment ε p := by
  let x := nativeStripMoserMoment ε p
  have hx : |x| < ε := p.property
  let η := nativeStripRelativePrimitive ε (B-A)
  have hη : η.IsSmooth := nativeStripRelativePrimitive_smooth ε _ hΔ
  obtain ⟨d,hd,huniform⟩ := nativeStripMoserCompactLevel_uniform ε A B hAsm hBsm hΔ hND x hx
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (show 0 < d/2 by positivity)
  let n : ℕ := m+1
  have hn : (0:ℝ) < (n:ℝ) := by unfold n; positivity
  let b : ℝ := 1 / (n:ℝ)
  have hb : 0 < b := by unfold b; positivity
  have hbd : b < d/2 := by simpa only [b,n,Nat.cast_add,Nat.cast_one] using hm
  let T : ℕ → ℝ := fun k => (k:ℝ) * b
  let J : ℕ → Set ℝ := fun k => Set.Ioo (-d/2) (T k+d/2)
  have hT0 : T 0 = 0 := by simp [T]
  have hTn : T n = 1 := by
    change (n:ℝ) * (1/(n:ℝ)) = 1
    field_simp [ne_of_gt hn]
  have hTnonneg (k : ℕ) : 0 ≤ T k := by unfold T; positivity
  have hTle (k : ℕ) (hk : k ≤ n) : T k ≤ 1 := by
    calc
      T k ≤ T n := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hb.le
      _ = 1 := hTn
  have hTsucc (k : ℕ) : T (k+1) = T k + b := by simp [T,add_mul]
  have hJopen (k : ℕ) : IsOpen (J k) := isOpen_Ioo
  have hJconn (k : ℕ) : IsPreconnected (J k) := (convex_Ioo _ _).isPreconnected
  have hJ0 (k : ℕ) : (0:ℝ) ∈ J k := by
    change -d/2 < 0 ∧ 0 < T k+d/2
    constructor <;> linarith only [hd,hTnonneg k]
  have hJself (k : ℕ) : T k ∈ J k := by
    change -d/2 < T k ∧ T k < T k+d/2
    constructor <;> linarith only [hd,hTnonneg k]
  have hMoment (k : ℕ) (ζ : ℝ → S) (hζ0 : ζ 0 = p)
      (hζ : NativeMoserSolvedOn A B η ζ (J k)) {t : ℝ} (ht : t ∈ J k) :
      nativeStripMoserMoment ε (ζ t) = x := by
    have hm' := nativeStripMoserSolvedOn_preserves_level ε a A B hΔ hD hA hB
      (hJopen k) (hJconn k) hζ ht (hJ0 k)
    rwa [hζ0] at hm'
  have hpaths (k : ℕ) (hk : k ≤ n) :
      ∃ ζ : ℝ → S, ζ 0 = p ∧ NativeMoserSolvedOn A B η ζ (J k) := by
    induction k with
    | zero =>
      obtain ⟨P,hP,hPd⟩ := huniform 0 (by simp) p (by rfl)
      let ζ : ℝ → S := fun t => P.eval ((0,p),t-0)
      have hi : ζ 0 = p := by simpa only [ζ,sub_zero] using P.initial_value (0,p) hP
      refine ⟨ζ,hi,(P.solves_at_le hP hPd).mono ?_⟩
      intro t ht
      change t ∈ Metric.ball (0:ℝ) d
      rw [Real.ball_eq_Ioo]
      change -d/2 < t ∧ t < T 0+d/2 at ht
      rw [hT0] at ht
      exact ⟨by linarith only [hd,ht.1],by linarith only [hd,ht.2]⟩
    | succ k ih =>
      have hkn : k ≤ n := Nat.le_of_succ_le hk
      obtain ⟨ζ,hζ0,hζ⟩ := ih hkn
      let u := T k
      let q := ζ u
      have hu : u ∈ Set.Icc (0:ℝ) 1 := ⟨hTnonneg k,hTle k hkn⟩
      have hq : q ∈ nativeMoserCompactLevel ε x := hMoment k ζ hζ0 hζ (hJself k)
      obtain ⟨P,hP,hPd⟩ := huniform u hu q hq
      let ξ : ℝ → S := fun t => P.eval ((u,q),t-u)
      let J' := Metric.ball u d
      have hξ : NativeMoserSolvedOn A B η ξ J' := P.solves_at_le hP hPd
      have hξu : ξ u = ζ u := by simpa only [ξ,sub_self,q] using P.initial_value (u,q) hP
      have hi : u ∈ J k ∩ J' := ⟨hJself k,Metric.mem_ball_self hd⟩
      have hInt : IsOpen (J k ∩ J') := (hJopen k).inter Metric.isOpen_ball
      have hIntConn : IsPreconnected (J k ∩ J') :=
        ((convex_Ioo _ _).inter (convex_ball u d)).isPreconnected
      have hEq : EqOn ζ ξ (J k ∩ J') :=
        nativeMoserSolvedOn_eqOn A B η hAsm hBsm hη hInt hIntConn
          (hζ.mono inter_subset_left) (hξ.mono inter_subset_right) hi hξu.symm
      obtain ⟨ψ,hψleft,_,hψ⟩ := nativeMoserSolvedOn_glue (hJopen k) Metric.isOpen_ball hζ hξ hEq
      refine ⟨ψ,(hψleft (hJ0 k)).trans hζ0,hψ.mono ?_⟩
      intro t ht
      change -d/2 < t ∧ t < T (k+1)+d/2 at ht
      by_cases htOld : t < T k+d/2
      · exact Or.inl ⟨ht.1,htOld⟩
      · right
        change t ∈ Metric.ball (T k) d
        rw [Real.ball_eq_Ioo]
        rw [hTsucc k] at ht
        exact ⟨by linarith only [not_lt.mp htOld,hd],by linarith only [ht.2,hbd]⟩
  obtain ⟨ζ,hζ0,hζ⟩ := hpaths n le_rfl
  refine ⟨J n,ζ,hJopen n,hJconn n,?_,hζ0,hζ,fun t ht => hMoment n ζ hζ0 hζ ht⟩
  intro t ht
  change -d/2 < t ∧ t < T n+d/2
  rw [hTn]
  exact ⟨by linarith only [hd,ht.1],by linarith only [hd,ht.2]⟩

end Strip
end CannasHarness.Smooth.Ch30NativeMoser
