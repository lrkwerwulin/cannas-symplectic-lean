import CannasHarness.Chapter30ActualParametricNativeTangentMap
import CannasHarness.Chapter30ActualCommonMarkedPullbackTangent
import CannasHarness.CodexAIGCSelectedStatements

/-! The original smooth actions on both actual marked tangent
pullback bundles and the true conjugated integrand of a given smooth
fibrewise-linear map. The parameter ranges over the whole original G;
there is no fixed-point or uniform-stabilizer assumption. Smoothness
is checked on the true total spaces and any genuine overlapping
trivializations. Neither an initial map nor an integral is constructed. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

noncomputable section
open Set Function Bundle Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualMarkedBundles

variable {D G W Z E M F N : Type*} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
local notation "IG" => 𝓘(ℝ,D)
local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)
local notation "TM" => TangentBundle IM M

/-- At the moving marked point a(g,z), apply the genuine
ambient derivative at i(z). Equivariance identifies the actual
ambient base via the lift theorem below. -/
def actualMarkedNativeTangentAction
    (a : SmoothAction D G W Z) (b : SmoothAction D G E M)
    (i : C^∞⟮IZ,Z;IM,M⟯) (q : G×ActualMarkedTangentBundle i) :
    ActualMarkedTangentBundle i :=
  ⟨a.action q.1 q.2.proj,(mfderiv IM IM (b.action q.1) (i q.2.proj) : E→L[ℝ]E) q.2.2⟩

theorem actual_markedNativeTangentAction_lift
    (a : SmoothAction D G W Z) (b : SmoothAction D G E M)
    (i : C^∞⟮IZ,Z;IM,M⟯) (he : ∀ g z, i (a.action g z) = b.action g (i z))
    (q : G×ActualMarkedTangentBundle i) :
    actualMarkedTangentLift i (actualMarkedNativeTangentAction a b i q) =
      actualParametricNativeTangentMap (D:=D) (fun p : G×M ↦ b.action p.1 p.2)
        (q.1,actualMarkedTangentLift i q.2) := by
  rcases q with ⟨g,⟨z,v⟩⟩
  exact (congrArg (fun m : M ↦ (⟨m,(mfderiv IM IM (b.action g) (i z) : E→L[ℝ]E) v⟩ : TM)) (he g z)).trans
    (actual_parametricNativeTangentMap_apply (fun p : G×M ↦ b.action p.1 p.2) b.smooth g (i z) v).symm

section JointAction
variable [IsManifold 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem actual_markedNativeTangentAction_contMDiff
    (a : SmoothAction D G W Z) (b : SmoothAction D G E M)
    (i : C^∞⟮IZ,Z;IM,M⟯) (he : ∀ g z, i (a.action g z) = b.action g (i z)) :
    ContMDiff ((IG).prod ((IZ).prod IM)) ((IZ).prod IM) ∞
      (actualMarkedNativeTangentAction a b i) := by
  apply (actual_markedTangentPullback_contMDiff_iff ((IG).prod ((IZ).prod IM)) i _).2
  have hP : ContMDiff ((IG).prod ((IZ).prod IM)) IZ ∞ (fun q : G×ActualMarkedTangentBundle i ↦ q.2.proj) :=
    (Bundle.contMDiff_proj ((i : Z→M) *ᵖ (TangentSpace IM))).comp contMDiff_snd
  have hL : ContMDiff ((IG).prod ((IZ).prod IM)) (IM).tangent ∞
      (fun q : G×ActualMarkedTangentBundle i ↦ actualMarkedTangentLift i q.2) :=
    (actual_markedTangentLift_contMDiff i).comp contMDiff_snd
  refine ⟨a.smooth.comp (contMDiff_fst.prodMk hP),?_⟩
  have hAct := actual_parametricNativeTangentMap_contMDiff (D:=D) (E:=E) (F:=E)
    (fun p : G×M ↦ b.action p.1 p.2) b.smooth
  have hA := hAct.comp (contMDiff_fst.prodMk hL)
  have hEq : actualMarkedTangentLift i ∘ actualMarkedNativeTangentAction a b i =
      actualParametricNativeTangentMap (D:=D) (fun p : G×M ↦ b.action p.1 p.2) ∘
        (fun q : G×ActualMarkedTangentBundle i ↦ (q.1,actualMarkedTangentLift i q.2)) :=
    funext (actual_markedNativeTangentAction_lift a b i he)
  rw [hEq]
  exact hA

end JointAction

/-- The input family is interpreted in the two real pullback tangent
bundles, not on coordinate-product stand-ins. Total-space
smoothness of this given family is a separate explicit assumption. -/
def actualMarkedLinearTotalMap (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (L : Z→E→L[ℝ]F) (t : ActualMarkedTangentBundle i₀) : ActualMarkedTangentBundle i₁ :=
  ⟨t.proj,L t.proj t.2⟩

/-- The literal unaveraged integrand, in the true output fibre: move
the input via g, apply the given family at the moved point, then
pull back via g⁻¹. -/
def actualMarkedHaarBundleIntegrand
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F)
    (q : G×ActualMarkedTangentBundle i₀) : ActualMarkedTangentBundle i₁ :=
  actualMarkedNativeTangentAction a b₁ i₁
    (q.1⁻¹,actualMarkedLinearTotalMap i₀ i₁ L (actualMarkedNativeTangentAction a b₀ i₀ q))

theorem actual_markedHaarBundleIntegrand_proj
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F)
    (q : G×ActualMarkedTangentBundle i₀) :
    (actualMarkedHaarBundleIntegrand a b₀ b₁ i₀ i₁ L q).proj = q.2.proj := by
  change a.action q.1⁻¹ (a.action q.1 q.2.proj) = q.2.proj
  rw [← a.mul,inv_mul_cancel,a.one]

theorem actual_markedHaarBundleIntegrand_fibre
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F)
    (g : G) (z : Z) (v : E) :
    (actualMarkedHaarBundleIntegrand a b₀ b₁ i₀ i₁ L (g,⟨z,v⟩)).2 =
      (mfderiv IN IN (b₁.action g⁻¹) (i₁ (a.action g z)) : F→L[ℝ]F)
        (L (a.action g z) ((mfderiv IM IM (b₀.action g) (i₀ z) : E→L[ℝ]E) v)) := rfl

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]

/-- Exact common open used by any two chosen actual bundle
trivializations. Both valid fibres are over the *same* z. -/
def actualMarkedHaarIntegrandCoordWindow
    {i₀ : C^∞⟮IZ,Z;IM,M⟯} {i₁ : C^∞⟮IZ,Z;IN,N⟯}
    (e₀ : Bundle.Trivialization E (Bundle.TotalSpace.proj : ActualMarkedTangentBundle i₀→Z))
    (e₁ : Bundle.Trivialization F (Bundle.TotalSpace.proj : ActualMarkedTangentBundle i₁→Z)) :
    Set (G×(Z×E)) :=
  {q | q.2.1 ∈ e₀.baseSet ∧ q.2.1 ∈ e₁.baseSet}

omit [Group G] in
theorem actual_markedHaarIntegrandCoordWindow_open
    {i₀ : C^∞⟮IZ,Z;IM,M⟯} {i₁ : C^∞⟮IZ,Z;IN,N⟯}
    (e₀ : Bundle.Trivialization E (Bundle.TotalSpace.proj : ActualMarkedTangentBundle i₀→Z))
    (e₁ : Bundle.Trivialization F (Bundle.TotalSpace.proj : ActualMarkedTangentBundle i₁→Z)) :
    IsOpen (actualMarkedHaarIntegrandCoordWindow (G:=G) e₀ e₁) :=
  (e₀.open_baseSet.inter e₁.open_baseSet).preimage (continuous_fst.comp continuous_snd)

variable [LieGroup 𝓘(ℝ,D) ∞ G]

/-- Joint smoothness on the whole of G times the true source total
space. Compactness is not needed for this pre-integration fact. -/
theorem actual_markedHaarBundleIntegrand_contMDiff
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F)
    (he₀ : ∀ g z, i₀ (a.action g z) = b₀.action g (i₀ z))
    (he₁ : ∀ g z, i₁ (a.action g z) = b₁.action g (i₁ z))
    (hL : ContMDiff ((IZ).prod IM) ((IZ).prod IN) ∞ (actualMarkedLinearTotalMap i₀ i₁ L)) :
    ContMDiff ((IG).prod ((IZ).prod IM)) ((IZ).prod IN) ∞
      (actualMarkedHaarBundleIntegrand a b₀ b₁ i₀ i₁ L) := by
  exact (actual_markedNativeTangentAction_contMDiff a b₁ i₁ he₁).comp
    (contMDiff_fst.inv.prodMk (hL.comp (actual_markedNativeTangentAction_contMDiff a b₀ i₀ he₀)))

/-- In every genuine pair of atlas trivializations the same
evaluated integrand is jointly smooth on the exact common open.
This uses actual inverse charts and the exact return to base z. -/
theorem actual_markedHaarBundleIntegrand_inCharts_contMDiffOn
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F)
    (he₀ : ∀ g z, i₀ (a.action g z) = b₀.action g (i₀ z))
    (he₁ : ∀ g z, i₁ (a.action g z) = b₁.action g (i₁ z))
    (hL : ContMDiff ((IZ).prod IM) ((IZ).prod IN) ∞ (actualMarkedLinearTotalMap i₀ i₁ L))
    (e₀ : Bundle.Trivialization E (Bundle.TotalSpace.proj : ActualMarkedTangentBundle i₀→Z))
    (e₁ : Bundle.Trivialization F (Bundle.TotalSpace.proj : ActualMarkedTangentBundle i₁→Z))
    [MemTrivializationAtlas e₀] [MemTrivializationAtlas e₁] :
    ContMDiffOn ((IG).prod ((IZ).prod IM)) IN ∞
      (fun q : G×(Z×E) ↦
        (e₁ (actualMarkedHaarBundleIntegrand a b₀ b₁ i₀ i₁ L (q.1,e₀.toOpenPartialHomeomorph.symm q.2))).2)
      (actualMarkedHaarIntegrandCoordWindow (G:=G) e₀ e₁) := by
  let U := actualMarkedHaarIntegrandCoordWindow (G:=G) e₀ e₁
  let ι : G×(Z×E)→G×ActualMarkedTangentBundle i₀ :=
    fun q ↦ (q.1,e₀.toOpenPartialHomeomorph.symm q.2)
  let K := actualMarkedHaarBundleIntegrand a b₀ b₁ i₀ i₁ L
  have hI : MapsTo Prod.snd U e₀.target := fun _ h ↦ e₀.mem_target.mpr h.1
  have hLift : ContMDiffOn ((IG).prod ((IZ).prod IM)) ((IZ).prod IM) ∞
      (fun q : G×(Z×E) ↦ e₀.toOpenPartialHomeomorph.symm q.2) U :=
    e₀.contMDiffOn_symm.comp contMDiff_snd.contMDiffOn hI
  have hWhole : ContMDiff ((IG).prod ((IZ).prod IM)) ((IZ).prod IN) ∞ K :=
    actual_markedHaarBundleIntegrand_contMDiff a b₀ b₁ i₀ i₁ L he₀ he₁ hL
  have hS : ContMDiffOn ((IG).prod ((IZ).prod IM)) ((IZ).prod IN) ∞ (K ∘ ι) U :=
    hWhole.comp_contMDiffOn (contMDiff_fst.contMDiffOn.prodMk hLift)
  have hTar : MapsTo (K ∘ ι) U e₁.source := by
    intro q hq
    apply e₁.mem_source.mpr
    change (actualMarkedHaarBundleIntegrand a b₀ b₁ i₀ i₁ L (ι q)).proj ∈ e₁.baseSet
    rw [actual_markedHaarBundleIntegrand_proj]
    change (e₀.toOpenPartialHomeomorph.symm q.2).proj ∈ e₁.baseSet
    rw [e₀.proj_symm_apply (hI hq)]
    exact hq.2
  exact ((e₁.contMDiffOn_iff hTar).1 hS).2

#print axioms actual_markedNativeTangentAction_lift
#print axioms actual_markedNativeTangentAction_contMDiff
#print axioms actual_markedHaarBundleIntegrand_proj
#print axioms actual_markedHaarBundleIntegrand_fibre
#print axioms actual_markedHaarBundleIntegrand_contMDiff
#print axioms actual_markedHaarIntegrandCoordWindow_open
#print axioms actual_markedHaarBundleIntegrand_inCharts_contMDiffOn
end CannasHarness.Smooth.Ch30ActualMarkedBundles
