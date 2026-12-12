import CannasHarness.Chapter30ActualNativeOrbitTranslation
import CannasHarness.Chapter30ActualFiniteSliceOrbitCover

/-! Choose the actual finite covering and its original invariant
open target so that the covering projection is also a native
local diffeomorphism on its *entire* product domain. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2350000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualNativeOrbitWindow
open Ch30FiniteCoverVolume

variable {D E F G X M : Type*} [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [ChartedSpace D G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TopologicalSpace X] [ChartedSpace E X] [LocallyCompactSpace X] [T2Space X]
  [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [MulAction G M] [ContinuousSMul G M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

/-- The atlas is the stock open-subtype atlas restricted twice. -/
@[reducible]
def actualNativeTwoOpenLevelsChart (V : Opens X) (W : Opens V) : ChartedSpace E W := by
  letI : ChartedSpace E V := TopologicalSpace.Opens.instChartedSpace (H:=E) V
  exact TopologicalSpace.Opens.instChartedSpace (H:=E) W

/-- The genuine finite quotient and native local diffeomorphism
refer to exactly the same original open image and phase map. -/
def ActualNativeFiniteOrbitWindowExists
    (H : Subgroup G) [MulAction H X] (s : X→M) (z : X) : Prop :=
    ∃ (V : Opens X) (hV : ∀ (a : H) x,a•x∈V ↔ x∈V) (hzV : z∈V),
      letI aV := actualRestrictedSliceAction H (V:Set X) hV
      letI : SMul H V := aV.toSMul
      ∃ (W : Opens V) (hW : ∀ (a : H) (x : V),a•x∈W ↔ x∈W),
        ∃ hO : IsOpen (actualSliceOrbitImage (G:=G) (s ∘ (Subtype.val : V→X)) (W:Set V)),
          (⟨z,hzV⟩ : V)∈W ∧
          (∀ g : G,g•s z∈actualSliceOrbitImage (G:=G) (s ∘ (Subtype.val : V→X)) (W:Set V)) ∧
          (letI := actualFiniteSliceDeckAction H (W:Set V) hW
           IsQuotientCoveringMap
             (actualSliceOrbitProjection (G:=G) (s ∘ (Subtype.val : V→X)) (W:Set V)) H) ∧
          (letI : ChartedSpace E W := actualNativeTwoOpenLevelsChart (E:=E) V W
           let O : Opens M := ⟨_,hO⟩
           letI : ChartedSpace F O := TopologicalSpace.Opens.instChartedSpace (H:=F) O
           IsLocalDiffeomorph ((ID).prod (IE)) IF ∞
             (actualSliceOrbitProjection (G:=G) (s ∘ (Subtype.val : V→X)) (W:Set V) : G×W→O))

/-- Restrict first to the finite invariant core of the literal
center product source. There the center chart (translated by the
actual group) supplies an inverse at every product point. The
previous topological argument is then applied to this same map,
not to a merely homeomorphic comparison model. -/
theorem exists_actual_native_finite_slice_orbit_window
    (H : Subgroup G) [Finite H] [MulAction H X] [ContinuousConstSMul H X]
    (s : X→M) (hs : Continuous s) (z : X) (hStab : H=MulAction.stabilizer G (s z))
    (hFix : ∀ a : H,a•z=z) (hEquiv : ∀ (a : H) (x : X),s (a•x)=a.val • s x)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (hact : ContMDiff ((ID).prod (IF)) IF ∞ (fun t : G×M=>t.1•t.2))
    (C : PartialDiffeomorph ((ID).prod (IE)) IF (G×X) M ∞)
    (hz : ((1:G),z)∈C.source) (hC : EqOn (actualSliceOrbitProduct (G:=G) s) C C.source) :
    ActualNativeFiniteOrbitWindowExists (D:=D) (E:=E) (F:=F) H s z := by
  let U : Set X := (fun x : X=>((1:G),x)) ⁻¹' C.source
  have hU : IsOpen U := C.open_source.preimage (continuous_const.prodMk continuous_id)
  let V : Opens X := ⟨actualFiniteSliceCore (H:=H) U,actualFiniteSliceCore_isOpen _ hU⟩
  have hV (a : H) (x : X) : a•x∈V ↔ x∈V := actualFiniteSliceCore_invariant U a x
  have hzV : z∈V := actualFiniteSliceCore_fixed_mem U z hz hFix
  let v₀ : V := ⟨z,hzV⟩
  letI aV := actualRestrictedSliceAction H (V:Set X) hV
  letI : SMul H V := aV.toSMul
  letI : ContinuousConstSMul H V := actualRestrictedSliceAction_continuous H (V:Set X) hV
  letI : LocallyCompactSpace V := V.2.locallyCompactSpace
  let sV : V→M := s ∘ Subtype.val
  let FV := actualSliceOrbitProduct (G:=G) sV
  let J : G×V→G×X := Prod.map id Subtype.val
  have hJ : IsLocalDiffeomorph ((ID).prod (IE)) ((ID).prod (IE)) ∞ J := actual_native_product_open_inclusion V
  have hAt (x : V) : IsLocalDiffeomorphAt ((ID).prod (IE)) IF ∞ FV (1,x) := by
    have hx : J (1,x)∈C.source := actualFiniteSliceCore_subset U x.2
    have hO : IsLocalDiffeomorphAt ((ID).prod (IE)) IF ∞ (actualSliceOrbitProduct (G:=G) s) (J (1,x)) :=
      ⟨C,hx,hC⟩
    exact (hJ (1,x)).comp IF M hO
  have hAll : IsLocalDiffeomorph ((ID).prod (IE)) IF ∞ FV := by
    rintro ⟨g,x⟩
    exact actual_native_orbit_local_diff_translate sV x g hmul hact (hAt x)
  obtain ⟨B,hB,hBeq⟩ := hAt v₀
  have hStab' : H=MulAction.stabilizer G (sV v₀) := hStab
  have hFix' (a : H) : a•v₀=v₀ := Subtype.ext (hFix a)
  have hEquiv' (a : H) (x : V) : sV (a•x)=a.val • sV x := hEquiv a x.val
  obtain ⟨W,hInv,hWo,hWz,hO,hCov⟩ := exists_actual_finite_slice_original_orbit_cover H
    sV (hs.comp continuous_subtype_val) v₀ hStab' hFix' hEquiv'
    B.toOpenPartialHomeomorph hB hBeq
  let U' : Opens V := ⟨W,hWo⟩
  letI : ChartedSpace E U' := actualNativeTwoOpenLevelsChart (E:=E) V U'
  let O : Opens M := ⟨_,hO⟩
  letI : ChartedSpace F O := TopologicalSpace.Opens.instChartedSpace (H:=F) O
  let Q : G×U'→O := actualSliceOrbitProjection (G:=G) sV W
  let K : G×U'→G×V := Prod.map id Subtype.val
  have hK : IsLocalDiffeomorph ((ID).prod (IE)) ((ID).prod (IE)) ∞ K := actual_native_product_open_inclusion U'
  have hQ : IsLocalDiffeomorph ((ID).prod (IE)) IF ∞ ((Subtype.val : O→M) ∘ Q) :=
    fun x=>(hK x).comp IF M (hAll (K x))
  have hQN : IsLocalDiffeomorph ((ID).prod (IE)) IF ∞ Q := actual_native_local_diff_lift_open_target ((ID).prod (IE)) O Q hQ
  refine ⟨V,hV,hzV,U',hInv,hO,hWz,?_,hCov,hQN⟩
  intro g
  exact ⟨(g,v₀),⟨mem_univ _,hWz⟩,rfl⟩

#print axioms exists_actual_native_finite_slice_orbit_window
end CannasHarness.Smooth.Ch30ActualNativeOrbitWindow
