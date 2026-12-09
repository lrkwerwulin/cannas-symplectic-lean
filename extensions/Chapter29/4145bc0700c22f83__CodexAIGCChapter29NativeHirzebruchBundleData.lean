import CannasHarness.CodexAIGCChapter29NativeHirzebruchTwist

/-! Actual projective base and the two continuous fiber coordinates
of the Hirzebruch quotient: remove the n-th power of the actual
Hopf phase in the base chart. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section

open Set Metric Topology
open scoped Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology

local notation "S₃" => ReebUnitSphere 1
local notation "CP₁" => HopfProjective 1
local notation "πₕ" => hopfProjectivization 1

abbrev hirzClass (n : ℕ) := Quotient.mk (hirzOrbitRel n)

def hirzBaseLevel (n : ℕ) (z : HirzLevel n) : CP₁ :=
  πₕ ((hirzLevelSpheresHomeomorph n) z).2

theorem hirzBaseLevel_continuous (n : ℕ) : Continuous (hirzBaseLevel n) :=
  (hopfProjection_continuous 1).comp (continuous_snd.comp (hirzLevelSpheresHomeomorph n).continuous)

theorem hirzBaseLevel_sameOrbit (n : ℕ) (x y : HirzLevel n) (h : hirzOrbitRel n x y) :
    hirzBaseLevel n x = hirzBaseLevel n y := by
  obtain ⟨g,hg⟩ := (hirzOrbitRel_iff n x y).1 h
  have hh : x = ⟨hirzScale n g y.val,(hirzConstraint_scale n g y.val).trans y.property⟩ :=
    Subtype.ext hg.symm
  unfold hirzBaseLevel
  rw [hh,hirzNormalizedScale_action]
  exact hopfCircleScale_projects 1 g.2 ((hirzLevelSpheresHomeomorph n) y).2

def hirzBase (n : ℕ) : HirzQuotient n → CP₁ :=
  Quotient.lift (hirzBaseLevel n) (hirzBaseLevel_sameOrbit n)

theorem hirzBase_continuous (n : ℕ) : Continuous (hirzBase n) :=
  (hirzBaseLevel_continuous n).quotient_lift _

def hirzBundleOpen (n : ℕ) (i : Fin 2) : Set (HirzQuotient n) :=
  (hirzBase n) ⁻¹' hopfAffineDomain 1 i

theorem hirzBundleOpen_isOpen (n : ℕ) (i : Fin 2) : IsOpen (hirzBundleOpen n i) :=
  (hopfAffineDomain_open 1 i).preimage (hirzBase_continuous n)

abbrev hirzRawOpen (n : ℕ) (i : Fin 2) :=
  (hirzClass n) ⁻¹' hirzBundleOpen n i

abbrev hirzOpenClass (n : ℕ) (i : Fin 2) :=
  (hirzBundleOpen n i).restrictPreimage (hirzClass n)

theorem hirzOpenClass_isQuotient (n : ℕ) (i : Fin 2) :
    IsQuotientMap (hirzOpenClass n i) :=
  (isQuotientMap_quotient_mk' (s := hirzOrbitRel n)).restrictPreimage_isOpen
    (hirzBundleOpen_isOpen n i)

def hirzRawBaseSphere (n : ℕ) (i : Fin 2) (z : hirzRawOpen n i) : hopfTotalOpen 1 i :=
  ⟨((hirzLevelSpheresHomeomorph n) z.val).2,
    (hopfAffineDomain_proj 1 i _).1 z.property⟩

theorem hirzRawBaseSphere_continuous (n : ℕ) (i : Fin 2) :
    Continuous (hirzRawBaseSphere n i) :=
  (continuous_snd.comp ((hirzLevelSpheresHomeomorph n).continuous.comp
    continuous_subtype_val)).subtype_mk _

def hirzRawPhase (n : ℕ) (i : Fin 2) (z : hirzRawOpen n i) : Circle :=
  hopfPhase 1 i (hirzRawBaseSphere n i z)

theorem hirzRawPhase_continuous (n : ℕ) (i : Fin 2) : Continuous (hirzRawPhase n i) :=
  (hopfPhase_contMDiff 1 i).continuous.comp (hirzRawBaseSphere_continuous n i)

def hirzFiberRead (n : ℕ) (i : Fin 2) (z : hirzRawOpen n i) : CP₁ :=
  πₕ (hirzTwist n (hirzRawPhase n i z)⁻¹ ((hirzLevelSpheresHomeomorph n) z.val).1)

theorem hirzFiberRead_continuous (n : ℕ) (i : Fin 2) : Continuous (hirzFiberRead n i) := by
  let c : hirzRawOpen n i → Circle := fun z ↦ (hirzRawPhase n i z)⁻¹
  let u : hirzRawOpen n i → S₃ := fun z ↦ ((hirzLevelSpheresHomeomorph n) z.val).1
  let t : Circle × S₃ → S₃ := fun z ↦ hirzTwist n z.1 z.2
  have hc : Continuous c := (hirzRawPhase_continuous n i).inv
  have hu : Continuous u :=
    continuous_fst.comp ((hirzLevelSpheresHomeomorph n).continuous.comp continuous_subtype_val)
  have hcu : Continuous (fun z ↦ (c z,u z)) := hc.prodMk hu
  have ht : Continuous (t ∘ fun z ↦ (c z,u z)) := (hirzTwist_continuous n).comp hcu
  have h : Continuous (πₕ ∘ (t ∘ fun z ↦ (c z,u z))) :=
    (hopfProjection_continuous 1).comp ht
  have he : hirzFiberRead n i = πₕ ∘ (t ∘ fun z ↦ (c z,u z)) := rfl
  rw [he]
  exact h

theorem hirzFiberRead_sameOrbit (n : ℕ) (i : Fin 2) (x y : hirzRawOpen n i)
    (h : hirzOrbitRel n x.val y.val) :
    hirzFiberRead n i x = hirzFiberRead n i y := by
  obtain ⟨g,hg⟩ := (hirzOrbitRel_iff n x.val y.val).1 h
  let w := hirzLevelSpheresHomeomorph n
  have hh : w x.val = hirzNormalizedScale n g (w y.val) :=
    (congrArg w (Subtype.ext hg.symm)).trans (hirzNormalizedScale_action n g y.val)
  have hbase : hirzRawBaseSphere n i x = hopfScaleOnOpen 1 i g.2 (hirzRawBaseSphere n i y) :=
    Subtype.ext (congrArg Prod.snd hh)
  have hphase : hirzRawPhase n i x = g.2 * hirzRawPhase n i y := by
    unfold hirzRawPhase
    rw [hbase,hopfPhase_scale]
  unfold hirzFiberRead
  rw [hphase,hh]
  change πₕ (hirzTwist n (g.2 * hirzRawPhase n i y)⁻¹
    (hirzDiagonalSphere (g.1*g.2^n) g.1 (w y.val).1)) = _
  rw [hirzTwist_detwist,hopfCircleScale_projects]

def hirzBundleForwardRaw (n : ℕ) (i : Fin 2) (z : hirzRawOpen n i) :
    hopfAffineDomain 1 i × CP₁ :=
  (⟨hirzBaseLevel n z.val,z.property⟩,hirzFiberRead n i z)

theorem hirzBundleForwardRaw_continuous (n : ℕ) (i : Fin 2) :
    Continuous (hirzBundleForwardRaw n i) :=
  (((hirzBaseLevel_continuous n).comp continuous_subtype_val).subtype_mk _).prodMk
    (hirzFiberRead_continuous n i)

theorem hirzBundleForwardRaw_sameOrbit (n : ℕ) (i : Fin 2) (x y : hirzRawOpen n i)
    (h : hirzOrbitRel n x.val y.val) :
    hirzBundleForwardRaw n i x = hirzBundleForwardRaw n i y :=
  Prod.ext (Subtype.ext (hirzBaseLevel_sameOrbit n x.val y.val h)) (hirzFiberRead_sameOrbit n i x y h)

def hirzBundleOut (n : ℕ) (i : Fin 2) (q : hirzBundleOpen n i) : hirzRawOpen n i :=
  ⟨Quotient.out q.val, by
    have h : hirzClass n (Quotient.out q.val) = q.val := Quotient.out_eq q.val
    change hirzClass n (Quotient.out q.val) ∈ hirzBundleOpen n i
    rw [h]
    exact q.property⟩

theorem hirzOpenClass_bundleOut (n : ℕ) (i : Fin 2) (q : hirzBundleOpen n i) :
    hirzOpenClass n i (hirzBundleOut n i q) = q :=
  Subtype.ext (Quotient.out_eq q.val)

def hirzBundleForward (n : ℕ) (i : Fin 2) (q : hirzBundleOpen n i) :
    hopfAffineDomain 1 i × CP₁ :=
  hirzBundleForwardRaw n i (hirzBundleOut n i q)

theorem hirzBundleForward_class (n : ℕ) (i : Fin 2) (x : hirzRawOpen n i) :
    hirzBundleForward n i (hirzOpenClass n i x) = hirzBundleForwardRaw n i x := by
  apply hirzBundleForwardRaw_sameOrbit
  apply Quotient.exact
  exact congrArg Subtype.val (hirzOpenClass_bundleOut n i (hirzOpenClass n i x))

theorem hirzBundleForward_continuous (n : ℕ) (i : Fin 2) :
    Continuous (hirzBundleForward n i) := by
  apply (hirzOpenClass_isQuotient n i).continuous_iff.2
  have h : hirzBundleForward n i ∘ hirzOpenClass n i = hirzBundleForwardRaw n i :=
    funext (hirzBundleForward_class n i)
  rw [h]
  exact hirzBundleForwardRaw_continuous n i

end CannasHarness.Delzant.Ch29Hirzebruch
