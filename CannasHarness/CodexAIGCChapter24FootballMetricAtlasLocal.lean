import CannasHarness.CodexAIGCChapter24FootballMetricLocalDiffeo

noncomputable section
open Set Topology
namespace CannasHarness.Smooth.Ch24Football
open CannasHarness.Smooth.Ch24WeightedCircle (circleRoots)

abbrev GaugeField := ℂ → ℂ → ℂ → ℝ

def GaugePullback (F G : GaugeField) (e : ℂ → ℂ) (s : Set ℂ) : Prop :=
  ∀ x ∈ s, ∀ u v : ℂ, G (e x) (fderiv ℝ e x u) (fderiv ℝ e x v) = F x u v

structure GaugeMetricChange (F G : GaugeField) (A B : Set ℂ) (x y : ℂ) where
  map : OpenPartialHomeomorph ℂ ℂ
  mem_source : x ∈ map.source
  at_center : map x = y
  source_subset : map.source ⊆ A
  target_subset : map.target ⊆ B
  smooth : ContDiffOn ℝ ⊤ map map.source
  smooth_inv : ContDiffOn ℝ ⊤ map.symm map.target
  metric : GaugePullback F G map map.source
  metric_inv : GaugePullback G F map.symm map.target

namespace GaugeMetricChange
variable {F G H : GaugeField} {A B D : Set ℂ} {x y z : ℂ}

def symm (e : GaugeMetricChange F G A B x y) : GaugeMetricChange G F B A y x where
  map := e.map.symm
  mem_source := Eq.mp (congrArg (fun a : ℂ => a ∈ e.map.target) e.at_center) (e.map.map_source e.mem_source)
  at_center := (congrArg (fun a : ℂ => e.map.symm a) e.at_center).symm.trans (e.map.left_inv e.mem_source)
  source_subset := e.target_subset
  target_subset := e.source_subset
  smooth := e.smooth_inv
  smooth_inv := e.smooth
  metric := e.metric_inv
  metric_inv := e.metric

private theorem pull_comp {a b : ℂ → ℂ} {s t r : Set ℂ}
    (hs : IsOpen s) (ht : IsOpen t)
    (ha : ContDiffOn ℝ ⊤ a s) (hb : ContDiffOn ℝ ⊤ b t)
    (hma : GaugePullback F G a s) (hmb : GaugePullback G H b t)
    (hr : r ⊆ s ∩ a ⁻¹' t) :
    GaugePullback F H (b ∘ a) r := by
  intro w hw u v
  obtain ⟨hwa,hwb⟩ := hr hw
  have da := ((ha w hwa).contDiffAt (hs.mem_nhds hwa)).differentiableAt (by simp)
  have db := ((hb (a w) hwb).contDiffAt (ht.mem_nhds hwb)).differentiableAt (by simp)
  rw [fderiv_comp w db da]
  exact (hmb _ hwb _ _).trans (hma _ hwa _ _)

def trans (e : GaugeMetricChange F G A B x y) (f : GaugeMetricChange G H B D y z) :
    GaugeMetricChange F H A D x z where
  map := e.map.trans f.map
  mem_source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨e.mem_source, Eq.mpr (congrArg (fun a : ℂ => a ∈ f.map.source) e.at_center) f.mem_source⟩
  at_center := (congrArg (fun a : ℂ => f.map a) e.at_center).trans f.at_center
  source_subset a ha := e.source_subset ((OpenPartialHomeomorph.trans_source e.map f.map ▸ ha).1)
  target_subset a ha := f.target_subset ((OpenPartialHomeomorph.trans_target e.map f.map ▸ ha).1)
  smooth := by
    change ContDiffOn ℝ ⊤ ((f.map : ℂ → ℂ) ∘ e.map) (e.map.trans f.map).source
    rw [OpenPartialHomeomorph.trans_source]
    exact f.smooth.comp (e.smooth.mono inter_subset_left) (fun _ h => h.2)
  smooth_inv := by
    change ContDiffOn ℝ ⊤ ((e.map.symm : ℂ → ℂ) ∘ f.map.symm) (e.map.trans f.map).target
    rw [OpenPartialHomeomorph.trans_target]
    exact e.smooth_inv.comp (f.smooth_inv.mono inter_subset_left) (fun _ h => h.2)
  metric := by
    change GaugePullback F H ((f.map : ℂ → ℂ) ∘ e.map) (e.map.trans f.map).source
    apply pull_comp e.map.open_source f.map.open_source e.smooth f.smooth e.metric f.metric
    rw [OpenPartialHomeomorph.trans_source]
  metric_inv := by
    change GaugePullback H F ((e.map.symm : ℂ → ℂ) ∘ f.map.symm) (e.map.trans f.map).target
    apply pull_comp f.map.open_target e.map.open_target f.smooth_inv e.smooth_inv f.metric_inv e.metric_inv
    rw [OpenPartialHomeomorph.trans_target]
end GaugeMetricChange

private def rotHome (k l : ℕ) (g : circleRoots k) : ℂ ≃ₜ ℂ where
  toFun := footballGaugeRotate k l g
  invFun := footballGaugeRotate k l g⁻¹
  left_inv u := by
    unfold footballGaugeRotate
    change ((↑(g.val⁻¹) : ℂ)^l) * ((g.val : ℂ)^l * u) = u
    rw [← mul_assoc,← mul_pow,← Circle.coe_mul,inv_mul_cancel,Circle.coe_one,one_pow,one_mul]
  right_inv u := by
    unfold footballGaugeRotate
    change ((g.val : ℂ)^l) * ((↑(g.val⁻¹) : ℂ)^l * u) = u
    rw [← mul_assoc,← mul_pow,← Circle.coe_mul,mul_inv_cancel,Circle.coe_one,one_pow,one_mul]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

private theorem rotSmooth (k l : ℕ) (g : circleRoots k) :
    ContDiff ℝ ⊤ (footballGaugeRotate k l g) := contDiff_const.mul contDiff_id

private theorem rotPull (k l : ℕ) (C : ℝ) (g : circleRoots k) (s : Set ℂ) :
    GaugePullback (footballGaugeBilinear k l C) (footballGaugeBilinear k l C)
      (footballGaugeRotate k l g) s := by
  let L : ℂ →L[ℝ] ℂ := ((g.val : ℂ)^l) • ContinuousLinearMap.id ℝ ℂ
  intro x hx u v
  have hd : HasFDerivAt (footballGaugeRotate k l g) L x := L.hasFDerivAt
  rw [hd.fderiv]
  exact footballGaugeBilinear_residual k l C g x u v

def footballGaugeRotationChange (k l : ℕ) (C : ℝ) (g : circleRoots k) (w : ℂ)
    (hw : w ∈ footballGaugeDisk l C) :
    GaugeMetricChange (footballGaugeBilinear k l C) (footballGaugeBilinear k l C)
      (footballGaugeDisk l C) (footballGaugeDisk l C) w (footballGaugeRotate k l g w) := by
  let e := rotHome k l g
  let A := footballGaugeDisk l C
  let E := e.toOpenPartialHomeomorphOfImageEq A (footballGaugeDisk_isOpen l C) A
    (by
      ext a
      constructor
      · rintro ⟨b,hb,rfl⟩
        exact footballGaugeRotate_mapsTo k l C g hb
      · intro ha
        exact ⟨e.symm a, footballGaugeRotate_mapsTo k l C g⁻¹ ha,e.apply_symm_apply a⟩)
  exact ⟨E,hw,rfl,subset_rfl,subset_rfl,(rotSmooth k l g).contDiffOn,
    (rotSmooth k l g⁻¹).contDiffOn,rotPull k l C g A,rotPull k l C g⁻¹ A⟩

abbrev GaugeOrbitMap (Q : Type) (A : Set ℂ) := A → Q

def GaugeMetricChange.Respects {Q : Type} {F G : GaugeField} {A B : Set ℂ} {x y : ℂ}
    (e : GaugeMetricChange F G A B x y) (p : GaugeOrbitMap Q A) (q : GaugeOrbitMap Q B) : Prop :=
  ∀ a (ha : a ∈ e.map.source),
    q ⟨e.map a, e.target_subset (e.map.map_source ha)⟩ = p ⟨a, e.source_subset ha⟩

theorem GaugeMetricChange.respects_symm {Q : Type} {F G : GaugeField} {A B : Set ℂ} {x y : ℂ}
    (e : GaugeMetricChange F G A B x y) (p : GaugeOrbitMap Q A) (q : GaugeOrbitMap Q B)
    (h : e.Respects p q) : e.symm.Respects q p := by
  intro a ha
  have he := h (e.map.symm a) (e.map.map_target ha)
  obtain eq := e.map.right_inv ha
  have H : (⟨e.map (e.map.symm a), e.target_subset (e.map.map_source (e.map.map_target ha))⟩ : B) = ⟨a, e.target_subset ha⟩ := Subtype.ext eq
  rw [H] at he
  exact he.symm

theorem GaugeMetricChange.respects_trans {Q : Type} {F G H : GaugeField} {A B D : Set ℂ} {x y z : ℂ}
    (e : GaugeMetricChange F G A B x y) (f : GaugeMetricChange G H B D y z)
    (p : GaugeOrbitMap Q A) (q : GaugeOrbitMap Q B) (r : GaugeOrbitMap Q D)
    (he : e.Respects p q) (hf : f.Respects q r) : (e.trans f).Respects p r := by
  intro a ha
  have h : a ∈ e.map.source ∩ e.map ⁻¹' f.map.source := (OpenPartialHomeomorph.trans_source e.map f.map) ▸ ha
  exact (hf (e.map a) h.2).trans (he a h.1)

def footballNorthOrbitMap (k l : ℕ) (C : ℝ) (hk : 0 < k) :
    GaugeOrbitMap (FootballQ k l C) (footballGaugeDisk l C) :=
  footballQ_mk k l C ∘ footballNorthGaugeLevel k l C hk

def footballSouthOrbitMap (k l : ℕ) (C : ℝ) (hl : 0 < l) :
    GaugeOrbitMap (FootballQ k l C) (footballGaugeDisk k C) :=
  (footballQSwap k l C).symm ∘ footballNorthOrbitMap l k C hl

theorem footballNorthOrbitMap_fiber (k l : ℕ) (C : ℝ) (hk : 0 < k) (x y : footballGaugeDisk l C) :
    footballNorthOrbitMap k l C hk x = footballNorthOrbitMap k l C hk y ↔
      ∃ g : circleRoots k, footballGaugeRotate k l g x.val = y.val := by
  letI := footballLevelAction k l (-C/2)
  letI := footballGaugeResidualAction k l C
  change Quotient.mk (MulAction.orbitRel Circle (FootballLevel k l (-C/2)))
    (footballNorthGaugeLevel k l C hk x) = Quotient.mk _
      (footballNorthGaugeLevel k l C hk y) ↔ _
  rw [Quotient.eq, footballNorthGauge_orbit_iff k l C hk x y]
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g⁻¹,congrArg Subtype.val (inv_smul_eq_iff.mpr hg.symm)⟩
  · rintro ⟨g,hg⟩
    have H : g • x = y := Subtype.ext hg
    exact ⟨g⁻¹, inv_smul_eq_iff.mpr H.symm⟩

theorem footballSameGaugeLocal (k l : ℕ) (C : ℝ) (hk : 0 < k) (x y : footballGaugeDisk l C)
    (h : footballNorthOrbitMap k l C hk x = footballNorthOrbitMap k l C hk y) :
    ∃ e : GaugeMetricChange (footballGaugeBilinear k l C) (footballGaugeBilinear k l C)
        (footballGaugeDisk l C) (footballGaugeDisk l C) x.val y.val,
      e.Respects (footballNorthOrbitMap k l C hk) (footballNorthOrbitMap k l C hk) := by
  obtain ⟨g,hg⟩ := (footballNorthOrbitMap_fiber k l C hk x y).mp h
  let ee := footballGaugeRotationChange k l C g x.val x.property
  have hr : ee.Respects (footballNorthOrbitMap k l C hk) (footballNorthOrbitMap k l C hk) := by
    intro a ha
    exact ((footballNorthOrbitMap_fiber k l C hk _ _).mpr ⟨g,rfl⟩).symm
  generalize y.val = yy at hg ⊢
  subst yy
  exact ⟨ee,hr⟩

theorem footballSouthOrbitMap_fiber (k l : ℕ) (C : ℝ) (hl : 0 < l) (x y : footballGaugeDisk k C) :
    footballSouthOrbitMap k l C hl x = footballSouthOrbitMap k l C hl y ↔
      ∃ g : circleRoots l, footballGaugeRotate l k g x.val = y.val := by
  change (footballQSwap k l C).symm _ = (footballQSwap k l C).symm _ ↔ _
  rw [(footballQSwap k l C).symm.injective.eq_iff]
  exact footballNorthOrbitMap_fiber l k C hl x y

theorem footballSameSouthGaugeLocal (k l : ℕ) (C : ℝ) (hl : 0 < l) (x y : footballGaugeDisk k C)
    (h : footballSouthOrbitMap k l C hl x = footballSouthOrbitMap k l C hl y) :
    ∃ e : GaugeMetricChange (footballGaugeBilinear l k C) (footballGaugeBilinear l k C)
        (footballGaugeDisk k C) (footballGaugeDisk k C) x.val y.val,
      e.Respects (footballSouthOrbitMap k l C hl) (footballSouthOrbitMap k l C hl) := by
  obtain ⟨e,he⟩ := footballSameGaugeLocal l k C hl x y ((footballQSwap k l C).symm.injective h)
  exact ⟨e,fun a ha => congrArg (footballQSwap k l C).symm (he a ha)⟩

theorem footballCrossGaugeLocal (k l : ℕ) (C : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hc : 0 < C) (hkl : k.Coprime l)
    (x : footballGaugeDisk l C) (y : footballGaugeDisk k C)
    (h : footballNorthOrbitMap k l C hk x = footballSouthOrbitMap k l C hl y) :
    ∃ e : GaugeMetricChange (footballGaugeBilinear k l C) (footballGaugeBilinear l k C)
        (footballGaugeDisk l C) (footballGaugeDisk k C) x.val y.val,
      e.Respects (footballNorthOrbitMap k l C hk) (footballSouthOrbitMap k l C hl) := by
  have hS : footballSouthOrbitMap k l C hl y ∈ footballSouthOpen k l C hk hl hc hkl := by
    change footballNorthOrbitMap l k C hl y ∈ footballNorthOpen l k C hl hk hc hkl.symm
    exact (footballNorthOpen_mk_iff l k C hl hk hc hkl.symm _).mpr
      (fun he => (footballGauge_on_level l k C y.val hl y.property).1.ne'
        (congrArg Complex.re he))
  have hn : x.val ≠ 0 :=
    (footballSouthOpen_mk_iff k l C hk hl hc hkl _).mp (h.symm ▸ hS)
  obtain ⟨E,hE,hm,hs,ht,hd,hi,hg,hgi⟩ :=
    footballOverlap_localSmoothInverse k l C x.val hk hl x.property hn
  let z : footballGaugeDisk k C := ⟨E x.val, (ht (E.map_source hm)).1⟩
  let e : GaugeMetricChange (footballGaugeBilinear k l C) (footballGaugeBilinear l k C)
      (footballGaugeDisk l C) (footballGaugeDisk k C) x.val z.val :=
    ⟨E,hm,rfl,fun _ ha => (hs ha).1,fun _ ha => (ht ha).1,hd,hi,hg,hgi⟩
  have he : e.Respects (footballNorthOrbitMap k l C hk) (footballSouthOrbitMap k l C hl) := by
    intro w hw
    have hs' := hs hw
    have H := footballOverlap_gaugeClass_eq k l C x.val w hk hl hs'.1 hs'.2
    dsimp only at H
    change footballSouthOrbitMap k l C hl ⟨E w, _⟩ = _
    have hEq : (⟨E w, (ht (E.map_source hw)).1⟩ : footballGaugeDisk k C) =
        ⟨footballOverlapMap k l C x.val w, (footballOverlapMap_matches_south k l C x.val w hk hl hs'.1 hs'.2).1⟩ :=
      Subtype.ext (congrFun hE w)
    rw [hEq]
    exact H
  have eqyz : footballSouthOrbitMap k l C hl z = footballSouthOrbitMap k l C hl y :=
    (he x.val hm).trans h
  obtain ⟨f,hf⟩ := footballSameSouthGaugeLocal k l C hl z y eqyz
  exact ⟨e.trans f, e.respects_trans f _ _ _ he hf⟩

theorem footballReverseCrossGaugeLocal (k l : ℕ) (C : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hc : 0 < C) (hkl : k.Coprime l)
    (x : footballGaugeDisk k C) (y : footballGaugeDisk l C)
    (h : footballSouthOrbitMap k l C hl x = footballNorthOrbitMap k l C hk y) :
    ∃ e : GaugeMetricChange (footballGaugeBilinear l k C) (footballGaugeBilinear k l C)
        (footballGaugeDisk k C) (footballGaugeDisk l C) x.val y.val,
      e.Respects (footballSouthOrbitMap k l C hl) (footballNorthOrbitMap k l C hk) := by
  obtain ⟨e,he⟩ := footballCrossGaugeLocal k l C hk hl hc hkl y x h.symm
  exact ⟨e.symm,e.respects_symm _ _ he⟩

theorem footballOrbitMaps_cover_by_opens (k l : ℕ) (C : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hc : 0 < C) (hkl : k.Coprime l) :
    IsOpen (range (footballNorthOrbitMap k l C hk)) ∧
      IsOpen (range (footballSouthOrbitMap k l C hl)) ∧
      range (footballNorthOrbitMap k l C hk) ∪ range (footballSouthOrbitMap k l C hl) = univ := by
  have north (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
      range (footballNorthOrbitMap a b C ha) = footballNorthOpen a b C ha hb hc hab := by
    letI := footballGaugeResidualAction a b C
    let e := footballNorthDiskHomeomorphOrbitOpen a b C ha hb hc hab
    have H (w : footballGaugeDisk b C) :
        (e (Quotient.mk (MulAction.orbitRel (circleRoots a) (footballGaugeDisk b C)) w)).val =
          footballNorthOrbitMap a b C ha w :=
      footballNorthDiskHomeomorphOrbitOpen_mk a b C ha hb hc hab w
    ext q
    constructor
    · rintro ⟨w,rfl⟩
      rw [← H w]
      exact (e _).property
    · intro hq
      obtain ⟨p,hp⟩ := e.surjective ⟨q,hq⟩
      obtain ⟨w,rfl⟩ := Quotient.exists_rep p
      exact ⟨w,(H w).symm.trans (congrArg Subtype.val hp)⟩
  have south : range (footballSouthOrbitMap k l C hl) = footballSouthOpen k l C hk hl hc hkl := by
    ext q
    change (∃ w, (footballQSwap k l C).symm (footballNorthOrbitMap l k C hl w) = q) ↔
      footballQSwap k l C q ∈ footballNorthOpen l k C hl hk hc hkl.symm
    rw [← north l k hl hk hkl.symm]
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨w, (by simpa using congrArg (footballQSwap k l C) hw)⟩
    · rintro ⟨w,hw⟩
      exact ⟨w, (by simpa using congrArg (footballQSwap k l C).symm hw)⟩
  rw [north k l hk hl hkl,south]
  exact ⟨footballNorthOpen_isOpen k l C hk hl hc hkl,
    footballSouthOpen_isOpen k l C hk hl hc hkl,footballGaugeOpens_cover k l C hk hl hc hkl⟩

private def bDom (k l : ℕ) (C : ℝ) : Bool → Set ℂ
  | false => footballGaugeDisk l C
  | true => footballGaugeDisk k C

private def bField (k l : ℕ) (C : ℝ) : Bool → GaugeField
  | false => footballGaugeBilinear k l C
  | true => footballGaugeBilinear l k C

private def bOrbit (k l : ℕ) (C : ℝ) (hk : 0 < k) (hl : 0 < l) :
    (b : Bool) → GaugeOrbitMap (FootballQ k l C) (bDom k l C b)
  | false => footballNorthOrbitMap k l C hk
  | true => footballSouthOrbitMap k l C hl

/-- Two-chart, representative-wise compatibility on the actual weighted
circle quotient; not an assembled groupoid or cocycle assertion. -/
theorem footballGaugeMetricLocalAtlas (k l : ℕ) (C : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hc : 0 < C) (hkl : k.Coprime l) :
    IsOpen (range (footballNorthOrbitMap k l C hk)) ∧
    IsOpen (range (footballSouthOrbitMap k l C hl)) ∧
    range (footballNorthOrbitMap k l C hk) ∪ range (footballSouthOrbitMap k l C hl) = univ ∧
    ∀ (i j : Bool) (x : bDom k l C i) (y : bDom k l C j),
      bOrbit k l C hk hl i x = bOrbit k l C hk hl j y →
      ∃ e : GaugeMetricChange (bField k l C i) (bField k l C j)
          (bDom k l C i) (bDom k l C j) x.val y.val,
        e.Respects (bOrbit k l C hk hl i) (bOrbit k l C hk hl j) := by
  obtain ⟨hn,hs,hc'⟩ := footballOrbitMaps_cover_by_opens k l C hk hl hc hkl
  refine ⟨hn,hs,hc',?_⟩
  intro i j x y h
  cases i <;> cases j
  · exact footballSameGaugeLocal k l C hk x y h
  · exact footballCrossGaugeLocal k l C hk hl hc hkl x y h
  · exact footballReverseCrossGaugeLocal k l C hk hl hc hkl x y h
  · exact footballSameSouthGaugeLocal k l C hl x y h

#print axioms footballGaugeRotationChange
#print axioms GaugeMetricChange.trans
#print axioms GaugeMetricChange.respects_symm
#print axioms GaugeMetricChange.respects_trans
#print axioms footballNorthOrbitMap_fiber
#print axioms footballSouthOrbitMap_fiber
#print axioms footballSameGaugeLocal
#print axioms footballSameSouthGaugeLocal
#print axioms footballCrossGaugeLocal
#print axioms footballReverseCrossGaugeLocal
#print axioms footballOrbitMaps_cover_by_opens
#print axioms footballGaugeMetricLocalAtlas
end CannasHarness.Smooth.Ch24Football
