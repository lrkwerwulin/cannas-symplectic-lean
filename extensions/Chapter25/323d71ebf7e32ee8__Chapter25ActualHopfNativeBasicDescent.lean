import CannasHarness.Chapter25ActualHopfNativeAffineConnection

/-! Original §25.3 reciprocal affine-connection statement on the
same round Hopf bundle used in §25.5. A genuine horizontal invariant
covector descends, and the difference of any two smooth normalized
invariant connections is the pullback of a unique native smooth base
covector. No manifold structure on the space of connections. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 480000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeBasicDescent
open Bundle Set Function Filter
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeSubmersion
open CannasHarness.Chapter25ActualHopfNativeVerticalKernel
open CannasHarness.Chapter25ActualHopfNativeConnectionSplit
open CannasHarness.Chapter25ActualHopfNativeAffineConnection
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
  bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "ITB" => ModelWithCorners.tangent IT
local notation "IBB" => ModelWithCorners.tangent IB
local notation "TB" => TangentBundle IT HopfS3
local notation "BB" => TangentBundle IB HopfS2

abbrev ActualHopfTotalCovector := (z : HopfS3) → TangentSpace IT z →L[ℝ] ℝ

def ActualHopfPhaseInvariant (D : ActualHopfTotalCovector) : Prop :=
  ∀ (g : RadianGroup) (z : HopfS3) (v : TangentSpace IT z),
    D (rotate g z) (mfderiv IT IT (rotate g) z v) = D z v

def ActualHopfHorizontalCovector (D : ActualHopfTotalCovector) : Prop :=
  ∀ (z : HopfS3) (v : TangentSpace IT z),
    mfderiv IT IB actualHopfRound z v = 0 → D z v = 0

private theorem basic_same_projection_at_point (D : ActualHopfTotalCovector)
    (hD : ActualHopfHorizontalCovector D) (z : HopfS3) (v w : TangentSpace IT z)
    (h : mfderiv IT IB actualHopfRound z v = mfderiv IT IB actualHopfRound z w) :
    D z v = D z w := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply hD
  rw [map_sub,h,sub_self]

private theorem basic_rotation_differential (g : RadianGroup) (z : HopfS3)
    (v : TangentSpace IT z) :
    mfderiv IT IB actualHopfRound (rotate g z) (mfderiv IT IT (rotate g) z v) =
      mfderiv IT IB actualHopfRound z v := by
  have hP : MDifferentiableAt IT IB actualHopfRound (rotate g z) :=
    actualHopfRound_contMDiff.mdifferentiableAt (by simp)
  have hR : MDifferentiableAt IT IT (rotate g) z :=
    (actualHopfConnection_rotate_contMDiff g).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply (f := rotate g) (g := actualHopfRound) z hP hR v
  have he : actualHopfRound ∘ rotate g = actualHopfRound :=
    funext (actualHopfRound_rotation g)
  rw [he] at h
  exact h.symm

/-- Independence of both the lift vector and the original point of
the same fibre. Comparison is by genuine fixed rotation of the round S³. -/
theorem actualHopfBasic_same_projection (D : ActualHopfTotalCovector)
    (hH : ActualHopfHorizontalCovector D) (hI : ActualHopfPhaseInvariant D)
    (z w : HopfS3) (hz : actualHopfRound z = actualHopfRound w)
    (v : TangentSpace IT z) (u : TangentSpace IT w)
    (hu : (mfderiv IT IB actualHopfRound z v : ℂ) =
        mfderiv IT IB actualHopfRound w u) :
    D z v = D w u := by
  obtain ⟨g,hg⟩ := (actualHopfRound_fibers w z).mp hz.symm
  subst w
  have h := basic_same_projection_at_point D hH (rotate g z)
    (mfderiv IT IT (rotate g) z v) u ((basic_rotation_differential g z v).trans hu)
  exact (hI g z v).symm.trans h

/-- Total extension of the literal cap section by its original
stereographic description. It is used only on the actual open cap. -/
def actualHopfExtendedCapSection (i : Fin 2) (b : HopfS2) : HopfS3 :=
  actualCapSection i (actualHopfCapOfCoordinate i (actualCapStereo i b))

theorem actualHopfExtendedCapSection_eq (i : Fin 2) (b : HopfS2) (hb : b ∈ cap i) :
    actualHopfExtendedCapSection i b = actualCapSection i ⟨b,hb⟩ := by
  apply congrArg (actualCapSection i)
  apply Subtype.ext
  change (actualCapStereo i).symm (actualCapStereo i b) = b
  exact (actualCapStereo i).left_inv ((actualCapStereo_source i).symm ▸ hb)

theorem actualHopfExtendedCapSection_contMDiffOn (i : Fin 2) :
    ContMDiffOn IB IT ∞ (actualHopfExtendedCapSection i) (cap i) := by
  have hC : ContMDiffOn IB IB ∞ (actualCapStereo i) (cap i) := by
    rw [← actualCapStereo_source i]
    exact contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (actualCapStereo_atlas i))
  exact (actualCapSection_contMDiff i).comp_contMDiffOn
    ((actualHopfCapOfCoordinate_contMDiff i).comp_contMDiffOn hC)

theorem actualHopfExtendedCapSection_projects (i : Fin 2) (b : HopfS2) (hb : b ∈ cap i) :
    actualHopfRound (actualHopfExtendedCapSection i b) = b := by
  rw [actualHopfExtendedCapSection_eq i b hb]
  exact actualCapSection_projection i ⟨b,hb⟩

theorem actualHopfExtendedCapSection_right_derivative (i : Fin 2)
    (b : HopfS2) (hb : b ∈ cap i) (u : TangentSpace IB b) :
    (mfderiv IT IB actualHopfRound (actualHopfExtendedCapSection i b)
      (mfderiv IB IT (actualHopfExtendedCapSection i) b u) : ℂ) = u := by
  let S := actualHopfExtendedCapSection i
  have hOn : ContMDiffOn IB IT ∞ S (cap i) := actualHopfExtendedCapSection_contMDiffOn i
  have hS : MDifferentiableAt IB IT S b :=
    (hOn.contMDiffAt ((actualCaps_open i).mem_nhds hb)).mdifferentiableAt (by simp)
  have hP : MDifferentiableAt IT IB actualHopfRound (S b) :=
    actualHopfRound_contMDiff.mdifferentiableAt (by simp)
  have he : actualHopfRound ∘ S =ᶠ[𝓝 b] (id : HopfS2 → HopfS2) := by
    filter_upwards [(actualCaps_open i).mem_nhds hb] with x hx
    exact actualHopfExtendedCapSection_projects i x hx
  have h := mfderiv_comp_apply (f := S) (g := actualHopfRound) b hP hS u
  have hid : mfderiv IB IB (actualHopfRound ∘ S) b = mfderiv IB IB id b :=
    he.mfderiv_eq
  rw [hid,mfderiv_id] at h
  exact h.symm

private def chosenCap (b : HopfS2) : Fin 2 := by
  classical
  exact if b ∈ cap 0 then 0 else 1

private theorem chosenCap_mem (b : HopfS2) : b ∈ cap (chosenCap b) := by
  by_cases h : b ∈ cap 0
  · simp [chosenCap,h]
  · simpa [chosenCap,h] using (actualCaps_cover b).resolve_left h

/-- Define one candidate on the original base. Smoothness below is not
inferred from the possibly discontinuous choice of cap. -/
def actualHopfDescendedCovector (D : ActualHopfTotalCovector) : ActualHopfBaseCovector :=
  fun b => (D (actualHopfExtendedCapSection (chosenCap b) b)).comp
    (mfderiv IB IT (actualHopfExtendedCapSection (chosenCap b)) b)

theorem actualHopfDescendedCovector_cap_formula (D : ActualHopfTotalCovector)
    (hH : ActualHopfHorizontalCovector D) (hI : ActualHopfPhaseInvariant D)
    (i : Fin 2) (b : HopfS2) (hb : b ∈ cap i) (u : TangentSpace IB b) :
    actualHopfDescendedCovector D b u = D (actualHopfExtendedCapSection i b)
      (mfderiv IB IT (actualHopfExtendedCapSection i) b u) := by
  let j := chosenCap b
  have hj : b ∈ cap j := chosenCap_mem b
  exact actualHopfBasic_same_projection D hH hI
    (actualHopfExtendedCapSection j b) (actualHopfExtendedCapSection i b)
    ((actualHopfExtendedCapSection_projects j b hj).trans
      (actualHopfExtendedCapSection_projects i b hb).symm)
    _ _ ((actualHopfExtendedCapSection_right_derivative j b hj u).trans
      (actualHopfExtendedCapSection_right_derivative i b hb u).symm)

theorem actualHopfDescendedCovector_pullback (D : ActualHopfTotalCovector)
    (hH : ActualHopfHorizontalCovector D) (hI : ActualHopfPhaseInvariant D) :
    actualHopfPullbackBaseCovector (actualHopfDescendedCovector D) = D := by
  funext z
  apply ContinuousLinearMap.ext
  intro v
  let b := actualHopfRound z
  let i := chosenCap b
  let u : TangentSpace IB b := mfderiv IT IB actualHopfRound z v
  have hb : b ∈ cap i := chosenCap_mem b
  exact actualHopfBasic_same_projection D hH hI
    (actualHopfExtendedCapSection i b) z (actualHopfExtendedCapSection_projects i b hb)
    _ v (actualHopfExtendedCapSection_right_derivative i b hb u)

theorem actualHopfDescendedCovector_eval_contMDiff (D : ActualHopfTotalCovector)
    (hD : ContMDiff ITB IR ∞ (fun p : TB => D p.1 p.2))
    (hH : ActualHopfHorizontalCovector D) (hI : ActualHopfPhaseInvariant D) :
    ContMDiff IBB IR ∞ (fun p : BB => actualHopfDescendedCovector D p.1 p.2) := by
  intro p
  let i := chosenCap p.1
  let U : Set BB := {q | q.1 ∈ cap i}
  let S := actualHopfExtendedCapSection i
  have hU : IsOpen U := (actualCaps_open i).preimage
    (FiberBundle.continuous_proj ℂ (TangentSpace IB))
  have hp : p ∈ U := chosenCap_mem p.1
  have hS : ContMDiffOn IB IT ∞ S (cap i) := actualHopfExtendedCapSection_contMDiffOn i
  have hUni : UniqueMDiffOn IB (cap i) := (actualCaps_open i).uniqueMDiffOn
  have hT : ContMDiffOn IBB ITB ∞ (tangentMapWithin IB IT S (cap i)) U :=
    hS.contMDiffOn_tangentMapWithin (by simp) hUni
  have hE : ContMDiffOn IBB IR ∞
      ((fun r : TB => D r.1 r.2) ∘ tangentMapWithin IB IT S (cap i)) U :=
    hD.comp_contMDiffOn hT
  refine (hE.congr ?_).contMDiffAt (hU.mem_nhds hp)
  intro q hq
  have hb : q.1 ∈ cap i := hq
  have hdiff : MDifferentiableAt IB IT S q.1 :=
    (hS.contMDiffAt ((actualCaps_open i).mem_nhds hb)).mdifferentiableAt (by simp)
  rw [Function.comp_apply,tangentMapWithin_eq_tangentMap (hUni _ hb) hdiff]
  exact actualHopfDescendedCovector_cap_formula D hH hI i q.1 hb q.2

theorem actualHopfPullbackBaseCovector_injective : Injective actualHopfPullbackBaseCovector := by
  intro η θ h
  apply actualHopfAffineConnection_injective 1 one_ne_zero
  funext z
  change actualHopfConnection z + (1 : ℝ) • actualHopfPullbackBaseCovector η z =
    actualHopfConnection z + (1 : ℝ) • actualHopfPullbackBaseCovector θ z
  rw [congrFun h z]

/-- The original two connection forms differ by an actual basic
covector. Normalization forces vanishing on the genuine vertical line. -/
theorem actualHopfConnection_difference_basic (A B : ActualHopfTotalCovector)
    (hA : ∀ z, A z (actualHopfVerticalGenerator z) = 1)
    (hB : ∀ z, B z (actualHopfVerticalGenerator z) = 1)
    (hIA : ActualHopfPhaseInvariant A) (hIB : ActualHopfPhaseInvariant B) :
    ActualHopfHorizontalCovector (fun z => A z - B z) ∧
      ActualHopfPhaseInvariant (fun z => A z - B z) := by
  constructor
  · intro z v hv
    have hker : v ∈ (mfderiv IT IB actualHopfRound z).ker := hv
    rw [actualHopfRound_mfderiv_kernel] at hker
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hker
    rw [← hc]
    change A z (c • actualHopfVerticalGenerator z) -
      B z (c • actualHopfVerticalGenerator z) = 0
    rw [map_smul,map_smul,hA z,hB z,sub_self]
  · intro g z v
    change A (rotate g z) (mfderiv IT IT (rotate g) z v) -
      B (rotate g z) (mfderiv IT IT (rotate g) z v) = A z v - B z v
    rw [hIA g z v,hIB g z v]

theorem actualHopfSmoothConnection_difference_existsUnique (A B : ActualHopfTotalCovector)
    (hA : ∀ z, A z (actualHopfVerticalGenerator z) = 1)
    (hB : ∀ z, B z (actualHopfVerticalGenerator z) = 1)
    (hIA : ActualHopfPhaseInvariant A) (hIB : ActualHopfPhaseInvariant B)
    (hSA : ContMDiff ITB IR ∞ (fun p : TB => A p.1 p.2))
    (hSB : ContMDiff ITB IR ∞ (fun p : TB => B p.1 p.2)) :
    ∃! η : ActualHopfBaseCovector,
      ContMDiff IBB IR ∞ (fun p : BB => η p.1 p.2) ∧
      actualHopfPullbackBaseCovector η = (fun z => A z - B z) := by
  let D : ActualHopfTotalCovector := fun z => A z - B z
  obtain ⟨hH,hI⟩ := actualHopfConnection_difference_basic A B hA hB hIA hIB
  have hsub : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 - p.2) :=
    (show ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ) from contDiff_fst).sub
      (show ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ) from contDiff_snd)
  have hD : ContMDiff ITB IR ∞ (fun p : TB => D p.1 p.2) :=
    hsub.contMDiff.comp (hSA.prodMk_space hSB)
  have hp := actualHopfDescendedCovector_pullback D hH hI
  refine ⟨actualHopfDescendedCovector D,
    ⟨actualHopfDescendedCovector_eval_contMDiff D hD hH hI,hp⟩,?_⟩
  intro θ hθ
  exact actualHopfPullbackBaseCovector_injective (hθ.2.trans hp.symm)

#print axioms actualHopfBasic_same_projection
#print axioms actualHopfExtendedCapSection_right_derivative
#print axioms actualHopfDescendedCovector_cap_formula
#print axioms actualHopfDescendedCovector_pullback
#print axioms actualHopfDescendedCovector_eval_contMDiff
#print axioms actualHopfConnection_difference_basic
#print axioms actualHopfSmoothConnection_difference_existsUnique
end CannasHarness.Chapter25ActualHopfNativeBasicDescent
