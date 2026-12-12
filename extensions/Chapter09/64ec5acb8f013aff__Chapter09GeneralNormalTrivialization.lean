import CannasHarness.Chapter09GeneralNormalFrames
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09GeneralNormalTrivialization
open Ch09NativeNormalFiber Ch09NormalChartMetric Ch09NormalChartData
open Ch09NormalComplementResolver Ch09GeneralNormalFrames Ch09NormalBundleTopology
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IZ" => ModelWithCorners.prod IF (ModelWithCorners.tangent IE)
attribute [local instance] Classical.propDecidable

def extension (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) (p : N)
    (z : N×TangentBundle IE M) : fixedNormal S g p :=
  coefficient (fixedNormal S g p) (D S p z.1)
    (((trivializationAt E (TangentSpace IE) (S.inclusion p)) z.2).2)

def ambientLift (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (z : N×fixedNormal S g p) : N×TangentBundle IE M :=
  (z.1,⟨S.inclusion z.1,
    (trivializationAt E (TangentSpace IE) (S.inclusion p)).symmL ℝ (S.inclusion z.1)
      (lift (fixedNormal S g p) (G S g p z.1) (D S p z.1) z.2)⟩)

def forward (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) (p : N)
    (n : OrthogonalNormalBundle S g) : N×fixedNormal S g p :=
  (n.1.1,extension S g p n.1)

def inverse (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) (p : N)
    (d : Data S g p) (z : N×fixedNormal S g p) : OrthogonalNormalBundle S g :=
  if h : z.1∈d.domain then orthogonalNormalPoint z.1 (fiberEquiv S g p d z.1 h z.2)
  else orthogonalNormalPoint z.1 0

omit [T2Space M] in
theorem forward_normal_point (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (d : Data S g p) (q : N) (hq : q∈d.domain) (v : orthogonalNormalFiber S g q) :
    forward S g p (orthogonalNormalPoint q v)=(q,(fiberEquiv S g p d q hq).symm v) := by
  apply Prod.ext
  · rfl
  · change coefficient (fixedNormal S g p) (D S p q)
      (vectorCoordinate S g p (orthogonalNormalPoint q v))=_
    rw [fiberEquiv_symm_apply,vectorCoordinate_frame S g p _ (d.domain_patch hq)]
    rfl

omit [T2Space M] in
theorem forward_inverse (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (d : Data S g p) (z : N×fixedNormal S g p) (hz : z.1∈d.domain) :
    forward S g p (inverse S g p d z)=z := by
  rw [inverse,dif_pos hz,forward_normal_point S g p d z.1 hz]
  rw [ContinuousLinearEquiv.symm_apply_apply]

omit [T2Space M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem normalPoint_eta (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (n : OrthogonalNormalBundle S g) :
    orthogonalNormalPoint n.1.1 ⟨(show E from n.1.2.snd),n.2.2⟩=n := by
  rcases n with ⟨⟨q,⟨r,v⟩⟩,hr,hv⟩
  change r=S.inclusion q at hr
  subst r
  rfl

omit [T2Space M] in
theorem inverse_forward (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (d : Data S g p) (n : OrthogonalNormalBundle S g) (hn : n.1.1∈d.domain) :
    inverse S g p d (forward S g p n)=n := by
  let q := n.1.1
  let v : orthogonalNormalFiber S g q := ⟨(show E from n.1.2.snd),n.2.2⟩
  have he : orthogonalNormalPoint q v=n := normalPoint_eta S g n
  calc
    inverse S g p d (forward S g p n)=
        inverse S g p d (forward S g p (orthogonalNormalPoint q v)) := congrArg (fun a : OrthogonalNormalBundle S g=>inverse S g p d (forward S g p a)) he.symm
    _ = orthogonalNormalPoint q v := by
      rw [forward_normal_point S g p d q hn,inverse,dif_pos hn,
        ContinuousLinearEquiv.apply_symm_apply]
    _ = n := he

omit [T2Space M] in
theorem inverse_projection (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (d : Data S g p) (z : N×fixedNormal S g p) :
    (inverse S g p d z).1.1=z.1 := by
  by_cases h : z.1∈d.domain <;> simp only [inverse,h,↓reduceDIte,orthogonalNormalPoint]

omit [T2Space M] in
theorem inverse_ambient (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (d : Data S g p) (z : N×fixedNormal S g p) (hz : z.1∈d.domain) :
    (inverse S g p d z).1=ambientLift S g p z := by
  rw [inverse,dif_pos hz]
  change (z.1,(⟨S.inclusion z.1,(fiberEquiv S g p d z.1 hz z.2).1⟩ : TangentBundle IE M))=_
  rw [fiberEquiv_apply]
  have h := congrArg (fun L : E→L[ℝ]E=>L (lift (fixedNormal S g p) (G S g p z.1) (D S p z.1) z.2))
    (chartFrame_symmL (S.inclusion p) (S.inclusion z.1) (d.domain_patch hz).2)
  exact congrArg (fun v : E=>(z.1,(⟨S.inclusion z.1,v⟩ : TangentBundle IE M))) h.symm

omit [T2Space M] in
/-- The normal chart's forward coefficient extends smoothly to a real
open ambient N×TM neighborhood. Its tangent-bundle base can vary. -/
theorem extension_smoothAt (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (d : Data S g p) (z : N×TangentBundle IE M) (hq : z.1∈d.domain)
    (hb : z.2.proj∈(trivializationAt E (TangentSpace IE) (S.inclusion p)).baseSet) :
    ContMDiffAt IZ 𝓘(ℝ,fixedNormal S g p) ∞ (extension S g p) z := by
  let e := trivializationAt E (TangentSpace IE) (S.inclusion p)
  have hC := (coefficient_smoothAt S g p d z.1 hq).comp z
    (contMDiffAt_fst (I := IF) (J := (IE).tangent))
  have hV : ContMDiffAt IZ IE ∞ (fun a : N×TangentBundle IE M=>(e a.2).2) z :=
    ((e.contMDiffAt_iff (IB := IE) (IM := IZ) (n := ∞) (e.mem_source.mpr hb)).mp
      contMDiffAt_snd).2
  exact hC.clm_apply hV

/-- The actual normal inverse has a genuine native C-infinity ambient
lift. Neither inverse smoothness nor normal frame smoothness is assumed. -/
theorem ambientLift_smoothAt (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (d : Data S g p) (z : N×fixedNormal S g p) (hz : z.1∈d.domain) :
    ContMDiffAt ((IF).prod 𝓘(ℝ,fixedNormal S g p)) IZ ∞ (ambientLift S g p) z := by
  let C := fixedNormal S g p
  let e := trivializationAt E (TangentSpace IE) (S.inclusion p)
  have hB : ContMDiffAt ((IF).prod 𝓘(ℝ,C)) IE ∞
      (fun a : N×C=>S.inclusion a.1) z := S.closedEmbedding.1.1.contMDiffAt.comp z contMDiffAt_fst
  have hLC : ContMDiffAt ((IF).prod 𝓘(ℝ,C)) IE ∞
      (fun a : N×C=>lift C (G S g p a.1) (D S p a.1) a.2) z :=
    ((lift_smoothAt S g p d z.1 hz).comp z contMDiffAt_fst).clm_apply contMDiffAt_snd
  have hb : S.inclusion z.1∈e.baseSet := by
    simpa [e,TangentBundle.trivializationAt_baseSet] using (d.domain_patch hz).2
  have he : (ambientLift S g p z).2∈e.source := e.mem_source.mpr hb
  have hT : ContMDiffAt ((IF).prod 𝓘(ℝ,C)) (IE).tangent ∞
      (fun a : N×C=>(ambientLift S g p a).2) z := by
    apply (e.contMDiffAt_iff (IB := IE) (IM := (IF).prod 𝓘(ℝ,C)) (n := ∞)
      (f := fun a : N×C=>(ambientLift S g p a).2) he).mpr
    refine ⟨hB,?_⟩
    apply hLC.congr_of_eventuallyEq
    have hn : ∀ᶠ a : N×C in 𝓝 z,a.1∈d.domain :=
      continuous_fst.continuousAt (d.open_domain.mem_nhds hz)
    filter_upwards [hn] with a ha
    have hba : S.inclusion a.1∈e.baseSet := by
      simpa [e,TangentBundle.trivializationAt_baseSet] using (d.domain_patch ha).2
    have h1 := Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hba
      (e.symmL ℝ (S.inclusion a.1) (lift C (G S g p a.1) (D S p a.1) a.2))
    exact h1.symm.trans (e.continuousLinearMapAt_symmL hba _)
  exact contMDiffAt_fst.prodMk hT

/-- Actual local trivialization of the ORIGINAL metric-normal subspace
topology in arbitrary codimension. All fiber vectors are covered above
the constructed base patch, not just a neighborhood of the zero vector. -/
def localTriv (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (d : Data S g p) :
    OpenPartialHomeomorph (OrthogonalNormalBundle S g) (N×fixedNormal S g p) where
  toPartialEquiv := {
    toFun := forward S g p
    invFun := inverse S g p d
    source := {n | n.1.1∈d.domain}
    target := d.domain×ˢuniv
    map_source' := fun _ hn=>⟨hn,mem_univ _⟩
    map_target' := fun z hz=>by
      change (inverse S g p d z).1.1∈d.domain
      rw [inverse_projection]
      exact hz.1
    left_inv' := fun n hn=>inverse_forward S g p d n hn
    right_inv' := fun z hz=>forward_inverse S g p d z hz.1 }
  open_source := d.open_domain.preimage (continuous_fst.comp continuous_subtype_val)
  open_target := d.open_domain.prod isOpen_univ
  continuousOn_toFun := by
    intro n hn
    have hp : ContinuousAt (fun a : OrthogonalNormalBundle S g=>a.1.1) n :=
      (continuous_fst.comp continuous_subtype_val).continuousAt
    have hb : n.1.2.proj∈(trivializationAt E (TangentSpace IE) (S.inclusion p)).baseSet := by
      rw [n.2.1]
      simpa [TangentBundle.trivializationAt_baseSet] using (d.domain_patch hn).2
    exact (hp.prodMk ((extension_smoothAt S g p d n.1 hn hb).continuousAt.comp
      continuous_subtype_val.continuousAt)).continuousWithinAt
  continuousOn_invFun := by
    intro z hz
    have hc : ContinuousAt (fun a : N×fixedNormal S g p=>(inverse S g p d a).1) z := by
      apply (ambientLift_smoothAt S g p d z hz.1).continuousAt.congr_of_eventuallyEq
      have hn : ∀ᶠ a : N×fixedNormal S g p in 𝓝 z,a.1∈d.domain :=
        continuous_fst.continuousAt (d.open_domain.mem_nhds hz.1)
      exact hn.mono (fun a ha=>inverse_ambient S g p d a ha)
    have hi : ContinuousAt (inverse S g p d) z := tendsto_subtype_rng.mpr hc
    exact hi.continuousWithinAt

#print axioms normalPoint_eta
#print axioms forward_normal_point
#print axioms forward_inverse
#print axioms inverse_forward
#print axioms inverse_projection
#print axioms inverse_ambient
#print axioms extension_smoothAt
#print axioms ambientLift_smoothAt
#print axioms localTriv
end CannasHarness.Smooth.Ch09GeneralNormalTrivialization
