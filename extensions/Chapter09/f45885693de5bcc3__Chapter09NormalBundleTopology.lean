import CannasHarness.Chapter09NormalLiftCharts
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NormalBundleTopology
open Ch09NativeNormalFiber Ch09NormalChartMetric Ch09NormalChartData
open Ch09NormalLiftCharts Ch09NormalBundleMaps Ch09NormalCoordinateSolver Ch13RawTwoFormPairing
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,CotangentModel F)

def vectorCoordinate (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (q₀ : N) (n : OrthogonalNormalBundle S g) : E :=
  ((trivializationAt E (TangentSpace IE) (S.inclusion q₀)) n.1.2).2

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem vectorCoordinate_frame (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (q₀ : N) (n : OrthogonalNormalBundle S g) (hq : n.1.1∈patch S q₀) :
    vectorCoordinate S g q₀ n=(frameE S q₀ n.1.1 hq).symm (show E from n.1.2.snd) := by
  rcases n with ⟨⟨q,⟨p,v⟩⟩,hbase,hv⟩
  change p=S.inclusion q at hbase
  subst p
  let e := trivializationAt E (TangentSpace IE) (S.inclusion q₀)
  have hb : S.inclusion q∈e.baseSet := by
    simpa [e,TangentBundle.trivializationAt_baseSet] using hq.2
  have h1 : (e (⟨S.inclusion q,v⟩ : TangentBundle IE M)).2=
      (show E →L[ℝ] E from e.continuousLinearMapAt ℝ (S.inclusion q)) v :=
    (Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hb v).symm
  exact h1.trans (congrArg (fun L : E →L[ℝ] E => L v)
    (chartFrame_forward (S.inclusion q₀) (S.inclusion q) hq.2))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem vectorCoordinate_continuousAt (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (n₀ : OrthogonalNormalBundle S g) :
    ContinuousAt (vectorCoordinate S g n₀.1.1) n₀ := by
  let e := trivializationAt E (TangentSpace IE) (S.inclusion n₀.1.1)
  have hb : n₀.1.2.proj∈e.baseSet := by
    rw [n₀.2.1]
    simp [e,TangentBundle.trivializationAt_baseSet]
  have he : ContinuousAt e n₀.1.2 := e.continuousAt (e.mem_source.mpr hb)
  exact (he.comp (f := fun n : OrthogonalNormalBundle S g => n.1.2) (x := n₀)
    (continuous_snd.comp continuous_subtype_val).continuousAt).snd

/-- Forward native Hom-bundle coordinate is the literal original
symplectic pairing with the actual embedding differential. -/
theorem toCotangent_chart_formula (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) (q₀ : N) (n : OrthogonalNormalBundle S g)
    (hq : n.1.1∈patch S q₀) :
    covectorChart q₀ (toCotangent S g w hLag n)=
      pair (twoFormFlat (W S w q₀ n.1.1)) (D S q₀ n.1.1) (vectorCoordinate S g q₀ n) := by
  rw [covectorChart_frame S q₀ (toCotangent S g w hLag n) hq]
  ext u
  change (toCotangent S g w hLag n).snd (frameF S q₀ n.1.1 hq u)=_
  rw [toCotangent_pair]
  symm
  change twoFormFlat (W S w q₀ n.1.1) (vectorCoordinate S g q₀ n) (D S q₀ n.1.1 u)=_
  rw [twoFormFlat_apply,vectorCoordinate_frame S g q₀ n hq]
  change w.form.inChart (S.inclusion q₀) ((chartAt E (S.inclusion q₀)) (S.inclusion n.1.1))
    ![(frameE S q₀ n.1.1 hq).symm (show E from n.1.2.snd),D S q₀ n.1.1 u]=_
  rw [twoFormChart_frame w.form (S.inclusion q₀) (S.inclusion n.1.1) hq.2]
  change w.form (S.inclusion n.1.1)
    ![frameE S q₀ n.1.1 hq ((frameE S q₀ n.1.1 hq).symm (show E from n.1.2.snd)),
      frameE S q₀ n.1.1 hq (D S q₀ n.1.1 u)]=_
  rw [ContinuousLinearEquiv.apply_symm_apply,D_frame_apply S q₀ n.1.1 hq]
  rfl

/-- The forward map is continuous for the EXISTING normal subspace
topology; that topology is not replaced by transport from cotangent. -/
theorem toCotangent_continuous (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) :
    Continuous (toCotangent S g w hLag) := by
  apply continuous_iff_continuousAt.mpr
  intro n₀
  let q₀ := n₀.1.1
  have hP : ContinuousAt (fun n : OrthogonalNormalBundle S g => n.1.1) n₀ :=
    (continuous_fst.comp continuous_subtype_val).continuousAt
  apply (continuousAt_hom_bundle (RingHom.id ℝ) (toCotangent S g w hLag)).mpr
  refine ⟨hP,?_⟩
  have hW := (W_smoothAt_center S w q₀).continuousAt.comp hP
  have hD := (D_smoothAt_center S q₀).continuousAt.comp hP
  have hV := vectorCoordinate_continuousAt S g n₀
  have hF : ContinuousAt (fun n : OrthogonalNormalBundle S g =>
      twoFormFlat (E := E) (W S w q₀ n.1.1)) n₀ :=
    (twoFormFlat (E := E)).continuous.continuousAt.comp hW
  apply ((hF.clm_apply hV).clm_comp hD).congr_of_eventuallyEq
  have hn : ∀ᶠ n : OrthogonalNormalBundle S g in 𝓝 n₀, n.1.1∈patch S q₀ :=
    hP ((patch_open S q₀).mem_nhds (patch_center S q₀))
  filter_upwards [hn] with n hq
  exact toCotangent_chart_formula S g w hLag q₀ n hq

/-- Continuity of the inverse follows from the derived native smooth
ambient map, not from an unproved inverse-continuity premise. -/
theorem ofCotangent_continuous [T2Space M] (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) :
    Continuous (ofCotangent S g w hLag) :=
  (ambientLift_smooth S g w hLag).continuous.subtype_mk (fun z => (ofCotangent S g w hLag z).2)

/-- Genuine homeomorphism for both original bundle topologies. -/
def homeomorph [T2Space M] (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) :
    OrthogonalNormalBundle S g ≃ₜ CotangentBundle F N where
  toEquiv := totalEquiv S g w hLag
  continuous_toFun := toCotangent_continuous S g w hLag
  continuous_invFun := ofCotangent_continuous S g w hLag

#print axioms vectorCoordinate_continuousAt
#print axioms toCotangent_chart_formula
#print axioms toCotangent_continuous
#print axioms ofCotangent_continuous
#print axioms homeomorph
end CannasHarness.Smooth.Ch09NormalBundleTopology
