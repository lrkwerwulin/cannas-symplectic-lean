import CannasHarness.Chapter04ActualNativeCotangentFiberReflection

/-! Original §4.1 twist: fix the first actual cotangent factor and
reflect the second. The signed pairings below are evaluated on the
genuine manifold derivatives in the two original cotangent charts.
The original product and original chart type are not changed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Bundle
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch04ActualCotangentProduct
open CannasHarness.Chapter20NativeCotangentExtChartOverlap

variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]

local notation "TX" => NativeCot (E := E) (M := X)
local notation "TY" => NativeCot (E := F) (M := Y)
local notation "IX" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,CDual E)
local notation "IY" => ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,CDual F)
local notation "I" => ModelWithCorners.prod IX IY
local notation "PX" => 𝓘(ℝ,CPhase E)
local notation "PY" => 𝓘(ℝ,CPhase F)

theorem nativeCotangentReflect_chart_jet (b : Y) (q : TY)
    (hq : q.proj ∈ (chartAt F b).source) :
    let L := cotExtChart (E := F) b
    (mfderiv IY PY L (nativeCotangentReflect q)).comp (mfderiv IY IY nativeCotangentReflect q) =
      (negateFiberPhase (E := F)).comp (mfderiv IY PY L q) := by
  let L := cotExtChart (E := F) b
  let R : TY → TY := nativeCotangentReflect
  let J : CPhase F →L[ℝ] CPhase F := negateFiberPhase
  have hsrc : q ∈ L.source := cotSingle_ext_source b q hq
  have hsrcR : R q ∈ L.source := cotSingle_ext_source b (R q) hq
  have ho : IsOpen L.source := isOpen_extChartAt_source _
  have hL₀ : MDifferentiableAt IY PY L q :=
    (cotActualExt_smoothAt_source IY (zeroCot (E := F) b) q hsrc).mdifferentiableAt (by simp)
  have hL₁ : MDifferentiableAt IY PY L (R q) :=
    (cotActualExt_smoothAt_source IY (zeroCot (E := F) b) (R q) hsrcR).mdifferentiableAt (by simp)
  have hR : MDifferentiableAt IY IY R q :=
    (nativeCotangentReflect_contMDiff q).mdifferentiableAt (by simp)
  have hJ : MDifferentiableAt PY PY J (L q) := J.differentiableAt.mdifferentiableAt
  have hg : L ∘ R =ᶠ[𝓝 q] (J : CPhase F → CPhase F) ∘ L := by
    filter_upwards [ho.mem_nhds hsrc] with y hy
    exact nativeCotangentReflect_in_chart b y ((cotActualExt_source_iff b y).1 hy)
  have hD : (mfderiv PY PY J (L q) : CPhase F →L[ℝ] CPhase F) = J :=
    mfderiv_eq_fderiv.trans J.hasFDerivAt.fderiv
  exact (mfderiv_comp q hL₁ hR).symm.trans (hg.mfderiv_eq.trans
    ((mfderiv_comp q hJ hL₀).trans
      (congrArg (fun B : CPhase F →L[ℝ] CPhase F => B.comp (mfderiv IY PY L q)) hD)))

def nativeCotangentProductTwist : (TX × TY) ≃ₘ⟮I,I⟯ (TX × TY) :=
  (Diffeomorph.refl IX TX ∞).prodCongr cotangentReflection

theorem nativeCotangentProductTwist_apply (z : TX × TY) :
    (nativeCotangentProductTwist : (TX × TY) ≃ₘ⟮I,I⟯ (TX × TY)) z =
      (z.1,nativeCotangentReflect z.2) := rfl

theorem nativeCotangentProductTwist_involution (z : TX × TY) :
    (nativeCotangentProductTwist : (TX × TY) ≃ₘ⟮I,I⟯ (TX × TY))
      (nativeCotangentProductTwist z) = z :=
  Prod.ext rfl (nativeCotangentReflect_involutive z.2)

def cotOriginalFactorCanonicalX (a : X) (p : TX)
    (u v : TangentSpace IX p) : ℝ :=
  canonicalPhase (mfderiv IX PX (cotExtChart a) p u) (mfderiv IX PX (cotExtChart a) p v)

def cotOriginalFactorCanonicalY (b : Y) (q : TY)
    (u v : TangentSpace IY q) : ℝ :=
  canonicalPhase (mfderiv IY PY (cotExtChart b) q u) (mfderiv IY PY (cotExtChart b) q v)

def cotOriginalProductSum (a : X) (b : Y) (z : TX × TY)
    (u v : TangentSpace I z) : ℝ :=
  cotOriginalFactorCanonicalX a z.1 u.1 v.1 + cotOriginalFactorCanonicalY b z.2 u.2 v.2

def cotOriginalProductDifference (a : X) (b : Y) (z : TX × TY)
    (u v : TangentSpace I z) : ℝ :=
  cotOriginalFactorCanonicalX a z.1 u.1 v.1 - cotOriginalFactorCanonicalY b z.2 u.2 v.2

theorem nativeCotangentProductTwist_chart_signed (a : X) (b : Y) (z : TX × TY)
    (hz : z.2.proj ∈ (chartAt F b).source) (u v : TangentSpace I z) :
    let S : (TX × TY) ≃ₘ⟮I,I⟯ (TX × TY) := nativeCotangentProductTwist
    cotOriginalProductDifference a b (S z) (mfderiv I I S z u) (mfderiv I I S z v) =
      cotOriginalProductSum a b z u v := by
  let S : (TX × TY) ≃ₘ⟮I,I⟯ (TX × TY) := nativeCotangentProductTwist
  let R : TY → TY := nativeCotangentReflect
  have hD : (mfderiv I I S z : (CPhase E × CPhase F) →L[ℝ] (CPhase E × CPhase F)) =
      (ContinuousLinearMap.id ℝ (CPhase E)).prodMap (mfderiv IY IY R z.2) := by
    change (mfderiv I I (Prod.map (id : TX → TX) R) z :
      (CPhase E × CPhase F) →L[ℝ] (CPhase E × CPhase F)) = _
    have hid : MDifferentiableAt IX IX (id : TX → TX) z.1 := mdifferentiableAt_id
    have hr : MDifferentiableAt IY IY R z.2 :=
      (nativeCotangentReflect_contMDiff z.2).mdifferentiableAt (by simp)
    rw [mfderiv_prodMap (p := z) hid hr,mfderiv_id]
    apply ContinuousLinearMap.ext
    intro w
    rfl
  have hU : (mfderiv I I S z u : CPhase E × CPhase F) = (u.1,mfderiv IY IY R z.2 u.2) :=
    congrArg (fun P : (CPhase E × CPhase F) →L[ℝ] (CPhase E × CPhase F) => P u) hD
  have hV : (mfderiv I I S z v : CPhase E × CPhase F) = (v.1,mfderiv IY IY R z.2 v.2) :=
    congrArg (fun P : (CPhase E × CPhase F) →L[ℝ] (CPhase E × CPhase F) => P v) hD
  have hN := nativeCotangentReflect_chart_jet b z.2 hz
  have hNV (w : CPhase F) :
      mfderiv IY PY (cotExtChart b) (R z.2) (mfderiv IY IY R z.2 w) =
        negateFiberPhase (mfderiv IY PY (cotExtChart b) z.2 w) :=
    congrArg (fun P : CPhase F →L[ℝ] CPhase F => P w) hN
  let q : TY := z.2
  change cotOriginalFactorCanonicalX a z.1 (mfderiv I I S z u).1 (mfderiv I I S z v).1 -
      cotOriginalFactorCanonicalY b (R q) (mfderiv I I S z u).2 (mfderiv I I S z v).2 =
    cotOriginalProductSum a b z u v
  rw [hU,hV]
  change cotOriginalFactorCanonicalX a z.1 u.1 v.1 -
      canonicalPhase
        (mfderiv IY PY (cotExtChart b) (R q) (mfderiv IY IY R q u.2))
        (mfderiv IY PY (cotExtChart b) (R q) (mfderiv IY IY R q v.2)) =
    cotOriginalFactorCanonicalX a z.1 u.1 v.1 +
      canonicalPhase (mfderiv IY PY (cotExtChart b) q u.2)
        (mfderiv IY PY (cotExtChart b) q v.2)
  rw [hNV u.2,hNV v.2,canonicalPhase_negateFiber,sub_neg_eq_add]

#print axioms nativeCotangentReflect_chart_jet
#print axioms nativeCotangentProductTwist_involution
#print axioms nativeCotangentProductTwist_chart_signed
end CannasHarness.Smooth.Ch04ActualCotangentProduct
