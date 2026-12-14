import CannasHarness.Chapter17ActualKodairaThurstonTorusLocalProduct
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! Real base lifts on an actual overlap differ locally by two fixed
integers. The second integer acts by the genuine shear on the actual
torus fiber coordinate, not by an assumed monodromy. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000

noncomputable section
open Set Function Topology

namespace CannasHarness.Ch17ActualKodairaThurston

def ktBundleBaseLift (s : KTRealPair) (u : KTUnitTorus) : KTRealPair :=
  (ktBundleBaseBranch s).symm u

theorem ktBundleBaseLift_mem (s : KTRealPair) {u : KTUnitTorus} (hu : u ∈ ktBundleWindow s) :
    ktBundleBaseLift s u ∈ ktBundleBaseBox s :=
  (ktBundleBaseBranch s).symm.map_source hu

theorem ktBundleBaseLift_proj (s : KTRealPair) {u : KTUnitTorus} (hu : u ∈ ktBundleWindow s) :
    ktTorusProj (ktBundleBaseLift s u) = u :=
  (ktBundleBaseBranch s).right_inv hu

theorem ktBundleBaseLift_continuousOn (s : KTRealPair) :
    ContinuousOn (ktBundleBaseLift s) (ktBundleWindow s) :=
  (ktBundleBaseBranch s).symm.continuousOn

def ktBundleFiberCoordinate (s : KTRealPair) (q : ktBundleTotalSet s) : KTUnitTorus :=
  (ktBundleTrivialization s q).2

theorem ktBundleFiberCoordinate_on_rep (s : KTRealPair) (z : ktBundleStrip s) :
    ktBundleFiberCoordinate s (ktBundleStripMk s z) = ktBundleFiberRaw z :=
  congrArg Prod.snd (ktBundleTrivialization_on_representative s z)

/-- The sign of the actual shear is determined by the change from the
s-lift to the t-lift of the same base point (not by the reverse change). -/
theorem ktBundleFiberCoordinate_change (s t : KTRealPair) (q : ActualKTQuotient)
    (hs : q ∈ ktBundleTotalSet s) (ht : q ∈ ktBundleTotalSet t) (a d : ℤ)
    (hshift : ktBundleBaseLift t (ktBundleProjection q) =
      ((ktBundleBaseLift s (ktBundleProjection q)).1+a,
       (ktBundleBaseLift s (ktBundleProjection q)).2+d)) :
    ktBundleFiberCoordinate t ⟨q,ht⟩ =
      ktTorusShear d (ktBundleFiberCoordinate s ⟨q,hs⟩) := by
  obtain ⟨z,hz⟩ := ktBundleStripMk_surjective s (⟨q,hs⟩ : ktBundleTotalSet s)
  have hπz : ktProjection z = q := congrArg Subtype.val hz
  have hpz : ktTorusProj (ktRealBase z) = ktBundleProjection q := congrArg ktBundleProjection hπz
  have hbz : ktBundleBaseLift s (ktBundleProjection q) = ktRealBase z := by
    rw [← hpz]
    exact (ktBundleBaseBranch s).left_inv z.2
  let g : Coordinates := ⟨a,0,0,d⟩
  let w := affineDeck g z
  have hbase : ktRealBase w = ktBundleBaseLift t (ktBundleProjection q) := by
    rw [hshift,hbz]
    exact ktRealBase_affineDeck g z
  have hw : w ∈ ktBundleStrip t := by
    change ktRealBase w ∈ ktBundleBaseBox t
    rw [hbase]
    exact ktBundleBaseLift_mem t ht
  have hπw : ktProjection w = q := by
    calc
      _ = ktProjection (printedGammaCoordinates g • (z : Phase)) := by rw [printedGammaCoordinates_smul]
      _ = _ := (ktProjection_smul _ _).trans hπz
  have hwq : ktBundleStripMk t ⟨w,hw⟩ = (⟨q,ht⟩ : ktBundleTotalSet t) := Subtype.ext hπw
  calc
    ktBundleFiberCoordinate t ⟨q,ht⟩ = ktBundleFiberCoordinate t (ktBundleStripMk t ⟨w,hw⟩) :=
      congrArg (ktBundleFiberCoordinate t) hwq.symm
    _ = ktBundleFiberRaw w := ktBundleFiberCoordinate_on_rep t ⟨w,hw⟩
    _ = ktTorusShear d (ktBundleFiberRaw z) := ktBundleFiberRaw_affineDeck g z
    _ = ktTorusShear d (ktBundleFiberCoordinate s ⟨q,hs⟩) := by
      rw [← hz,ktBundleFiberCoordinate_on_rep]

/-- Every point of every base overlap has an open neighborhood on which
the actual bundle transition is one fixed additive torus automorphism.
Hence the original topological bundle is flat, with the integer shear
as its genuine transition group. -/
theorem ktBundle_actual_flat_transitions (s t : KTRealPair) (u : KTUnitTorus)
    (hs : u ∈ ktBundleWindow s) (ht : u ∈ ktBundleWindow t) :
    ∃ V : Set KTUnitTorus, ∃ a d : ℤ, IsOpen V ∧ u ∈ V ∧
      ∃ hV : V ⊆ ktBundleWindow s ∩ ktBundleWindow t,
        (∀ v ∈ V, ktBundleBaseLift t v =
           ((ktBundleBaseLift s v).1+a,(ktBundleBaseLift s v).2+d)) ∧
        ∀ (q : ActualKTQuotient) (hq : ktBundleProjection q ∈ V),
          ktBundleFiberCoordinate t ⟨q,(hV hq).2⟩ =
            ktTorusShear d (ktBundleFiberCoordinate s ⟨q,(hV hq).1⟩) := by
  obtain ⟨a,d,hshift⟩ := (ktTorusProj_eq_iff (ktBundleBaseLift s u) (ktBundleBaseLift t u)).1
    ((ktBundleBaseLift_proj s hs).trans (ktBundleBaseLift_proj t ht).symm)
  let translate (r : KTRealPair) : KTRealPair := (r.1+a,r.2+d)
  let f := translate ∘ ktBundleBaseLift s
  let V := ktBundleWindow s ∩ f ⁻¹' ktBundleBaseBox t
  have htranslate : Continuous translate :=
    (continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)
  have hf : ContinuousOn f (ktBundleWindow s) := htranslate.comp_continuousOn (ktBundleBaseLift_continuousOn s)
  have ho : IsOpen V := hf.isOpen_inter_preimage (ktBundleWindow_isOpen s) (ktBundleBaseBox_isOpen t)
  have hmem : u ∈ V := ⟨hs,show translate (ktBundleBaseLift s u) ∈ ktBundleBaseBox t by
    change ((ktBundleBaseLift s u).1+(a : ℝ),(ktBundleBaseLift s u).2+(d : ℝ)) ∈ ktBundleBaseBox t
    rw [← hshift]
    exact ktBundleBaseLift_mem t ht⟩
  have hproj (v : KTUnitTorus) (hv : v ∈ V) : ktTorusProj (f v) = v := by
    have he := (ktTorusProj_eq_iff (ktBundleBaseLift s v) (f v)).2 ⟨a,d,rfl⟩
    exact he.symm.trans (ktBundleBaseLift_proj s hv.1)
  have hsub : V ⊆ ktBundleWindow s ∩ ktBundleWindow t :=
    fun v hv => ⟨hv.1,⟨f v,hv.2,hproj v hv⟩⟩
  have h_lifts (v : KTUnitTorus) (hv : v ∈ V) :
      ktBundleBaseLift t v = ((ktBundleBaseLift s v).1+a,(ktBundleBaseLift s v).2+d) :=
    ktTorusProj_injOn_baseBox t (ktBundleBaseLift_mem t (hsub hv).2) hv.2
      ((ktBundleBaseLift_proj t (hsub hv).2).trans (hproj v hv).symm)
  exact ⟨V,a,d,ho,hmem,hsub,h_lifts,
    fun q hq => ktBundleFiberCoordinate_change s t q (hsub hq).1 (hsub hq).2 a d (h_lifts _ hq)⟩

#print axioms ktBundleBaseLift_proj
#print axioms ktBundleFiberCoordinate_change
#print axioms ktBundle_actual_flat_transitions

end CannasHarness.Ch17ActualKodairaThurston
