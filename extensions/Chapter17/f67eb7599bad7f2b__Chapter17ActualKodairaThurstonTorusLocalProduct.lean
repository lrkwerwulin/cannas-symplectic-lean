import CannasHarness.Chapter17ActualKodairaThurstonTorusProjection
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.Linarith

/-! Local product homeomorphisms for the literal original projection.
Two open quotient maps from the same real strip are compared by proving
that their actual fibers coincide. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000

noncomputable section
open Set Function Topology

namespace CannasHarness.Ch17ActualKodairaThurston

def ktBundleBaseBox (s : KTRealPair) : Set KTRealPair :=
  Ioo (s.1-1/3) (s.1+1/3) ×ˢ Ioo (s.2-1/3) (s.2+1/3)

def ktBundleWindow (s : KTRealPair) : Set KTUnitTorus := ktTorusProj '' ktBundleBaseBox s

def ktBundleStrip (s : KTRealPair) : Set Phase := ktRealBase ⁻¹' ktBundleBaseBox s

def ktBundleTotalSet (s : KTRealPair) : Set ActualKTQuotient := ktBundleProjection ⁻¹' ktBundleWindow s

theorem ktBundleBaseBox_isOpen (s : KTRealPair) : IsOpen (ktBundleBaseBox s) := isOpen_Ioo.prod isOpen_Ioo

theorem ktBundleBaseBox_self (s : KTRealPair) : s ∈ ktBundleBaseBox s :=
  ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem ktBundleWindow_isOpen (s : KTRealPair) : IsOpen (ktBundleWindow s) :=
  ktTorusProj_isOpenQuotientMap.isOpenMap _ (ktBundleBaseBox_isOpen s)

theorem ktBundleStrip_isOpen (s : KTRealPair) : IsOpen (ktBundleStrip s) :=
  (ktBundleBaseBox_isOpen s).preimage ktRealBase_continuous

theorem ktBundleTotalSet_isOpen (s : KTRealPair) : IsOpen (ktBundleTotalSet s) :=
  (ktBundleWindow_isOpen s).preimage ktBundleProjection_continuous

theorem ktTorusProj_injOn_baseBox (s : KTRealPair) : InjOn ktTorusProj (ktBundleBaseBox s) := by
  intro u hu v hv h
  obtain ⟨a,d,he⟩ := (ktTorusProj_eq_iff u v).1 h
  have ha : v.1 = u.1+(a : ℝ) := congrArg Prod.fst he
  have hd : v.2 = u.2+(d : ℝ) := congrArg Prod.snd he
  have hA : |(a : ℝ)| < 1 := abs_lt.mpr
    ⟨by linarith only [hv.1.1,hu.1.2,ha],by linarith only [hv.1.2,hu.1.1,ha]⟩
  have hD : |(d : ℝ)| < 1 := abs_lt.mpr
    ⟨by linarith only [hv.2.1,hu.2.2,hd],by linarith only [hv.2.2,hu.2.1,hd]⟩
  have hA0 : a = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hA)
  have hD0 : d = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hD)
  rw [he,hA0,hD0]
  simp

/-- The actual real lift of the torus base on the specified window. -/
def ktBundleBaseBranch (s : KTRealPair) : OpenPartialHomeomorph KTRealPair KTUnitTorus :=
  OpenPartialHomeomorph.ofContinuousOpen
    ((ktTorusProj_injOn_baseBox s).toPartialEquiv ktTorusProj (ktBundleBaseBox s))
    ktTorusProj_isOpenQuotientMap.continuous.continuousOn
    ktTorusProj_isOpenQuotientMap.isOpenMap (ktBundleBaseBox_isOpen s)

@[simp] theorem ktBundleBaseBranch_apply (s u : KTRealPair) :
    ktBundleBaseBranch s u = ktTorusProj u := rfl

@[simp] theorem ktBundleBaseBranch_source (s : KTRealPair) :
    (ktBundleBaseBranch s).source = ktBundleBaseBox s := rfl

@[simp] theorem ktBundleBaseBranch_target (s : KTRealPair) :
    (ktBundleBaseBranch s).target = ktBundleWindow s := rfl

def ktBundleStripMk (s : KTRealPair) (z : ktBundleStrip s) : ktBundleTotalSet s :=
  ⟨ktProjection z,⟨ktRealBase z,z.2,rfl⟩⟩

/-- Every point of the actual inverse image lifts to the specified strip,
by applying an actual Γ element with the required base integer shifts. -/
theorem ktBundleStripMk_surjective (s : KTRealPair) : Surjective (ktBundleStripMk s) := by
  intro q
  obtain ⟨z,hz⟩ := ktProjection_isOpenQuotientMap.surjective (q : ActualKTQuotient)
  have hwin : ktBundleBaseRaw z ∈ ktBundleWindow s := by
    change ktBundleProjection (ktProjection z) ∈ ktBundleWindow s
    rw [hz]
    exact q.2
  obtain ⟨u,hu,hclass⟩ := hwin
  obtain ⟨a,d,hcode⟩ := (ktTorusProj_eq_iff (ktRealBase z) u).1 hclass.symm
  let g : Coordinates := ⟨a,0,0,d⟩
  let w := affineDeck g z
  have hb : ktRealBase w = u := (ktRealBase_affineDeck g z).trans hcode.symm
  have hw : w ∈ ktBundleStrip s := by
    change ktRealBase w ∈ ktBundleBaseBox s
    rwa [hb]
  refine ⟨⟨w,hw⟩,Subtype.ext ?_⟩
  change ktProjection w = (q : ActualKTQuotient)
  calc
    _ = ktProjection (printedGammaCoordinates g • z) := by rw [printedGammaCoordinates_smul]
    _ = _ := (ktProjection_smul _ _).trans hz

theorem ktBundleStripMk_isOpenQuotientMap (s : KTRealPair) : IsOpenQuotientMap (ktBundleStripMk s) where
  surjective := ktBundleStripMk_surjective s
  continuous := (ktProjection_isOpenQuotientMap.continuous.comp continuous_subtype_val).subtype_mk _
  isOpenMap := (ktProjection_isOpenQuotientMap.isOpenMap.restrict (ktBundleStrip_isOpen s)).subtype_mk _

/-- Real coordinate product decomposition of the strip, before
taking the genuine two additive-circle quotients of the fiber. -/
def ktBundleStripRealProduct (s : KTRealPair) :
    ktBundleStrip s ≃ₜ ktBundleBaseBox s × KTRealPair where
  toFun z := (⟨ktRealBase z,z.2⟩,ktRealFiber z)
  invFun uv := ⟨ktPhaseOfBaseFiber uv.1 uv.2,by
    change ktRealBase (ktPhaseOfBaseFiber uv.1 uv.2) ∈ ktBundleBaseBox s
    rw [ktRealBase_of_parts]
    exact uv.1.2⟩
  left_inv z := Subtype.ext (ktPhaseOfBaseFiber_parts z)
  right_inv uv := Prod.ext (Subtype.ext (ktRealBase_of_parts uv.1 uv.2)) (ktRealFiber_of_parts uv.1 uv.2)
  continuous_toFun :=
    ((ktRealBase_continuous.comp continuous_subtype_val).subtype_mk _).prodMk
      (ktRealFiber_continuous.comp continuous_subtype_val)
  continuous_invFun :=
    (ktPhaseOfBaseFiber_continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _

def ktBundleStripProduct (s : KTRealPair) : ktBundleStrip s → ktBundleBaseBox s × KTUnitTorus :=
  Prod.map id ktTorusProj ∘ ktBundleStripRealProduct s

theorem ktBundleStripProduct_isOpenQuotientMap (s : KTRealPair) :
    IsOpenQuotientMap (ktBundleStripProduct s) :=
  (IsOpenQuotientMap.id.prodMap ktTorusProj_isOpenQuotientMap).comp
    (ktBundleStripRealProduct s).isOpenQuotientMap

/-- On one small base box, the two maps from the strip have exactly
the same fibers: a,d must be zero and b,c are precisely the fiber periods. -/
theorem ktBundleStrip_sameFibers (s : KTRealPair) (x y : ktBundleStrip s) :
    ktBundleStripProduct s x = ktBundleStripProduct s y ↔ ktBundleStripMk s x = ktBundleStripMk s y := by
  constructor
  · intro h
    have hbase : ktRealBase x = ktRealBase y :=
      congrArg (fun uv : ktBundleBaseBox s × KTUnitTorus => uv.1.val) h
    have hfiber : ktTorusProj (ktRealFiber x) = ktTorusProj (ktRealFiber y) := congrArg Prod.snd h
    obtain ⟨b,c,hbc⟩ := (ktTorusProj_eq_iff (ktRealFiber x) (ktRealFiber y)).1 hfiber
    let g : Coordinates := ⟨0,b,c,0⟩
    have hbNew : ktRealBase (affineDeck g x) = ktRealBase y := by
      rw [ktRealBase_affineDeck]
      change ((x : Phase) 0+((0 : ℤ) : ℝ),(x : Phase) 2+((0 : ℤ) : ℝ)) = ktRealBase y
      simpa only [Int.cast_zero,add_zero,ktRealBase] using hbase
    have hfNew : ktRealFiber (affineDeck g x) = ktRealFiber y := by
      change (affineDeck g x 1,affineDeck g x 3) = _
      rw [affineDeck_eval_one,affineDeck_eval_three,hbc]
      simp [ktRealFiber,g]
    have hxy : affineDeck g x = (y : Phase) := by
      calc
        _ = ktPhaseOfBaseFiber (ktRealBase (affineDeck g x)) (ktRealFiber (affineDeck g x)) :=
          (ktPhaseOfBaseFiber_parts _).symm
        _ = _ := by rw [hbNew,hfNew,ktPhaseOfBaseFiber_parts]
    exact Subtype.ext ((ktProjection_eq_iff_exists_smul x y).2
      ⟨printedGammaCoordinates g,(printedGammaCoordinates_smul _ _).trans hxy⟩)
  · intro h
    have hp : ktProjection x = ktProjection y := congrArg Subtype.val h
    have hb : ktRealBase x = ktRealBase y :=
      ktTorusProj_injOn_baseBox s x.2 y.2 (congrArg ktBundleProjection hp)
    obtain ⟨γ,he⟩ := (ktProjection_eq_iff_exists_smul x y).1 hp
    let g := printedGammaCoordinates.symm γ
    have he' : affineDeck g x = (y : Phase) := (actual_gamma_smul_readout γ x).symm.trans he
    have hbaseDeck := congrArg ktRealBase he'
    rw [ktRealBase_affineDeck,← hb] at hbaseDeck
    have hde : (x : Phase) 2 + (g.d : ℝ) = (x : Phase) 2 := congrArg Prod.snd hbaseDeck
    have hd0 : g.d = 0 := by
      have hd : (g.d : ℝ) = 0 := by linarith only [hde]
      exact_mod_cast hd
    have hF := ktBundleFiberRaw_affineDeck g x
    rw [he',hd0] at hF
    have hF' : ktBundleFiberRaw x = ktBundleFiberRaw y := by
      simpa [ktTorusShear] using hF.symm
    exact Prod.ext (Subtype.ext hb) hF'

section CommonQuotient

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {f : X → Y} {g : X → Z}

private def factorSameFibers (hf : IsOpenQuotientMap f) (g : X → Z) (y : Y) : Z :=
  g (Classical.choose (hf.surjective y))

omit [TopologicalSpace Z] in
private theorem factorSameFibers_comp (hf : IsOpenQuotientMap f)
    (hfib : ∀ u v, f u = f v ↔ g u = g v) (x : X) :
    factorSameFibers hf g (f x) = g x :=
  (hfib _ x).1 (Classical.choose_spec (hf.surjective (f x)))

private theorem factorSameFibers_continuous (hf : IsOpenQuotientMap f) (hg : Continuous g)
    (hfib : ∀ u v, f u = f v ↔ g u = g v) : Continuous (factorSameFibers hf g) := by
  apply hf.isQuotientMap.continuous_iff.2
  rw [show factorSameFibers hf g ∘ f = g from funext (factorSameFibers_comp hf hfib)]
  exact hg

private def comparableQuotientsHomeomorph (hf : IsOpenQuotientMap f) (hg : IsOpenQuotientMap g)
    (hfib : ∀ u v, f u = f v ↔ g u = g v) : Y ≃ₜ Z where
  toFun := factorSameFibers hf g
  invFun := factorSameFibers hg f
  left_inv y := by
    obtain ⟨x,rfl⟩ := hf.surjective y
    rw [factorSameFibers_comp hf hfib,factorSameFibers_comp hg (fun u v => (hfib u v).symm)]
  right_inv z := by
    obtain ⟨x,rfl⟩ := hg.surjective z
    rw [factorSameFibers_comp hg (fun u v => (hfib u v).symm),factorSameFibers_comp hf hfib]
  continuous_toFun := factorSameFibers_continuous hf hg.continuous hfib
  continuous_invFun := factorSameFibers_continuous hg hf.continuous (fun u v => (hfib u v).symm)

end CommonQuotient

def ktBundleStripComparison (s : KTRealPair) : ktBundleBaseBox s × KTUnitTorus ≃ₜ ktBundleTotalSet s :=
  comparableQuotientsHomeomorph (ktBundleStripProduct_isOpenQuotientMap s)
    (ktBundleStripMk_isOpenQuotientMap s) (ktBundleStrip_sameFibers s)

theorem ktBundleStripComparison_apply (s : KTRealPair) (z : ktBundleStrip s) :
    ktBundleStripComparison s (ktBundleStripProduct s z) = ktBundleStripMk s z :=
  factorSameFibers_comp (ktBundleStripProduct_isOpenQuotientMap s) (ktBundleStrip_sameFibers s) z

/-- Actual local product of the original orbit quotient over its
natural circle-valued base projection. -/
def ktBundleTrivialization (s : KTRealPair) :
    ktBundleTotalSet s ≃ₜ ktBundleWindow s × KTUnitTorus :=
  (ktBundleStripComparison s).symm.trans
    ((ktBundleBaseBranch s).toHomeomorphSourceTarget.prodCongr (Homeomorph.refl KTUnitTorus))

theorem ktBundleTrivialization_on_representative (s : KTRealPair) (z : ktBundleStrip s) :
    ktBundleTrivialization s (ktBundleStripMk s z) =
      (⟨ktBundleBaseRaw z,(ktBundleStripMk s z).2⟩,ktBundleFiberRaw z) := by
  have h : (ktBundleStripComparison s).symm (ktBundleStripMk s z) = ktBundleStripProduct s z :=
    (ktBundleStripComparison s).injective
      (((ktBundleStripComparison s).apply_symm_apply _).trans (ktBundleStripComparison_apply s z).symm)
  change ((ktBundleBaseBranch s).toHomeomorphSourceTarget.prodCongr (Homeomorph.refl KTUnitTorus))
    ((ktBundleStripComparison s).symm (ktBundleStripMk s z)) = _
  rw [h]
  rfl

theorem ktBundleTrivialization_projection (s : KTRealPair) (q : ktBundleTotalSet s) :
    (ktBundleTrivialization s q).1.val = ktBundleProjection q := by
  obtain ⟨z,rfl⟩ := ktBundleStripMk_surjective s q
  rw [ktBundleTrivialization_on_representative]
  rfl

theorem ktBundle_has_actual_local_products (u : KTUnitTorus) :
    ∃ U : Set KTUnitTorus, u ∈ U ∧ IsOpen U ∧ IsOpen (ktBundleProjection ⁻¹' U) ∧
      ∃ e : (ktBundleProjection ⁻¹' U : Set ActualKTQuotient) ≃ₜ U × KTUnitTorus,
        ∀ q, (e q).1.val = ktBundleProjection q := by
  obtain ⟨s,rfl⟩ := ktTorusProj_isOpenQuotientMap.surjective u
  exact ⟨ktBundleWindow s,⟨s,ktBundleBaseBox_self s,rfl⟩,ktBundleWindow_isOpen s,
    ktBundleTotalSet_isOpen s,ktBundleTrivialization s,ktBundleTrivialization_projection s⟩

#print axioms ktTorusProj_injOn_baseBox
#print axioms ktBundleStripMk_surjective
#print axioms ktBundleStrip_sameFibers
#print axioms ktBundleTrivialization_on_representative
#print axioms ktBundleTrivialization_projection
#print axioms ktBundle_has_actual_local_products

end CannasHarness.Ch17ActualKodairaThurston
