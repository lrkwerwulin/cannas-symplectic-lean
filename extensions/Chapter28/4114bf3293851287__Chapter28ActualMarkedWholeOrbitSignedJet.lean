import CannasHarness.Chapter28ActualMarkedHamiltonianTubeSelection
import CannasHarness.Chapter28ActualTubeWholeOrbitDifferential
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open LinearMap (BilinForm)
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMarkedWholeOrbitSignedJet
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualMarkedSymplecticFiber
open CannasHarness.Chapter28ActualMarkedHamiltonianTubeSelection
open CannasHarness.Chapter28ActualPrescribedBochnerOrbitTube
open CannasHarness.Chapter28ActualBochnerInvariantTransverseSlice
open CannasHarness.Chapter28ActualBochnerParameterAction
open CannasHarness.Chapter28ActualTubeWholeOrbitDifferential
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K D E G M : Type} [Fintype K] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "L₀" => (K→Circle)
local notation "D₀" => CircleProductModel K
local notation "Iᴸ" => 𝓘(ℝ,D₀)
local notation "IM" => 𝓘(ℝ,E)
local instance stockCharts : ChartedSpace D₀ L₀ := standardCircleProductChartedSpace K
local instance stockLie : LieGroup Iᴸ ∞ L₀ := standardCircleProductLieGroup K
local notation "OJ" => (actualMarkedOrbitJet (D:=D₀) (E:=E) (L:=L₀) (M:=M))
/-- An actual local tube preserving the true compact actions with
a whole zero-orbit signed symplectic jet over that exact tube. The
coordinates cover every original tangent direction by actual
continuous linear equivalences, not only tangent-to-orbit slots. -/
def ActualMarkedWholeOrbitSignedTube
    (ψ : SmoothAction D G E M) (a : SmoothAction D₀ L₀ E M)
    (p : M) (hp : ∀ g : G,ψ.action g p=p) (B : M→BilinForm ℝ E) (hn : (B p).Nondegenerate)
    (W T : Submodule ℝ E)
    (hT : IsCompl T ((B p).orthogonal ((OJ) a p).toLinearMap.range))
    (hDis : Disjoint T W) (hO : Injective ((OJ) a p)) : Prop :=
  let Y₀ := (T⊔W : Submodule ℝ E)
  let IP₀ := 𝓘(ℝ,D₀).prod 𝓘(ℝ,Y₀)
  ∃ (c : OpenPartialHomeomorph M E)(hz : (0:E)∈c.target)
    (hC : ActualBochnerParameterCompatible ψ p hp Y₀ c),
    let X := actualBochnerSliceOpen Y₀ c
    let s := actualBochnerSliceMap Y₀ c
    let z : X := ⟨(0:Y₀),hz⟩
    letI := actualBochnerParameterMulAction ψ p hp Y₀ c hC
    s z=p ∧
    ∃ (V : Set X)(F : PartialDiffeomorph IP₀ IM (L₀×X) M ∞),
      IsOpen V ∧ z∈V ∧ (∀ h : G,∀ x : X,h•x∈V ↔ x∈V) ∧
      F.source=(univ×ˢV) ∧ F.target=(fun q : L₀×X↦a.action q.1 (s q.2)) '' (univ×ˢV) ∧
      (∀ (g : G)(l : L₀)(q : L₀×X),F (l*q.1,g•q.2)=a.action l (ψ.action g (F q))) ∧
      (∀ (g : G)(l : L₀),∀ x∈F.target,a.action l (ψ.action g x)∈F.target) ∧
      (∀ l : L₀,F (l,z)=a.action l p ∧ a.action l p∈F.target) ∧
      ∀ (l : L₀)(u v : D₀)(x y : (D₀→L[ℝ]ℝ)×W),
        let J : (D₀×Y₀)→L[ℝ]E := mfderiv IP₀ IM (F : L₀×X→M) (l,z)
        let L := actualTubeLeftJetEquiv (D:=D₀) (Y:=Y₀) z l
        let S := actualMarkedFiberEquiv ((OJ) a p) hO (B p) hn W T hT hDis
        B (F (l,z)) (J (L (u,S x))) (J (L (v,S y)))=
          y.1 u-x.1 v+B p x.2.val y.2.val

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The actual marked tube's exact whole zero-orbit tensor follows
from true native product jets and original preservation of the
original bilinear symplectic field by the original complement. -/
theorem actualMarkedWholeOrbitSignedTube_of_tube
    (ψ : SmoothAction D G E M) (a : SmoothAction D₀ L₀ E M)
    (p : M) (hp : ∀ g : G,ψ.action g p=p) (B : M→BilinForm ℝ E) (hn : (B p).Nondegenerate)
    (W T : Submodule ℝ E)
    (hT : IsCompl T ((B p).orthogonal ((OJ) a p).toLinearMap.range)) (hDis : Disjoint T W) (hO : Injective ((OJ) a p))
    (hTube : ActualPrescribedBochnerOrbitTube (D:=D) (B:=D₀) (E:=E) (G:=G) (L:=L₀) (M:=M) ψ a p hp (T⊔W))
    (hL : ∀ (l : L₀)(m : M)(u v : E),
      let J : E→L[ℝ]E := mfderiv IM IM (a.action l) m
      B (a.action l m) (J u) (J v)=B m u v)
    (hPair : ∀ (u v : D₀)(x y : (D₀→L[ℝ]ℝ)×W),
      let S := actualMarkedFiberEquiv ((OJ) a p) hO (B p) hn W T hT hDis
      B p (((OJ) a p) u+(S x).val) (((OJ) a p) v+(S y).val)=y.1 u-x.1 v+B p x.2.val y.2.val) :
    ActualMarkedWholeOrbitSignedTube (K:=K) (D:=D) (E:=E) (G:=G) (M:=M) ψ a p hp B hn W T hT hDis hO := by
  obtain ⟨c,hz,hC,hCtr,hj,V,C,hV,hzV,hInv,hSrc,hTgt,hC₀,hEqui,hTinv,hOrbit⟩ := hTube
  let Y₀ := (T⊔W : Submodule ℝ E)
  let IP₀ := 𝓘(ℝ,D₀).prod 𝓘(ℝ,Y₀)
  let X := actualBochnerSliceOpen Y₀ c
  let s := actualBochnerSliceMap Y₀ c
  let z : X := ⟨(0:Y₀),hz⟩
  let S := actualMarkedFiberEquiv ((OJ) a p) hO (B p) hn W T hT hDis
  let J (l : L₀) : (D₀×Y₀)→L[ℝ]E := mfderiv IP₀ IM (C:L₀×X→M) (l,z)
  let Q (l : L₀) : E→L[ℝ]E := mfderiv IM IM (a.action l) p
  have hCenter : s z=p := hCtr
  have hAt (l : L₀) : (l,z)∈C.source := by
    rw [hSrc]
    exact ⟨mem_univ _,hzV⟩
  have hCeq (l : L₀) : C (l,z)=a.action l p :=
    (hC₀ (l,z)).trans (congrArg (a.action l) hCenter)
  have eD : (mfderiv Iᴸ IM (fun l : L₀↦a.action l (s z)) (1:L₀) : D₀→L[ℝ]E)=((OJ) a p) := by
    let d (f : L₀→M) : D₀→L[ℝ]E := mfderiv Iᴸ IM f (1:L₀)
    exact congrArg d (funext fun l↦congrArg (a.action l) hCenter)
  have hJ (u : D₀)(v : Y₀) : J 1 (u,v)=((OJ) a p) u+v.val := by
    have he := actualTubeDifferential_center a s z C (hAt 1) hC₀
    have he' : J 1=((OJ) a p).coprod Y₀.subtypeL :=
      he.trans (congrArg₂ (fun A : D₀→L[ℝ]E↦fun B : Y₀→L[ℝ]E↦A.coprod B) eD hj)
    exact (congrArg (fun f : (D₀×Y₀)→L[ℝ]E↦f (u,v)) he')
  have hNat (l : L₀)(w : D₀×Y₀) :
      J l (actualTubeLeftJetEquiv (D:=D₀) (Y:=Y₀) z l w)=Q l (J 1 w) := by
    have h := actualTubeDifferential_covariant a s z C hAt hC₀ l
    have hQ : (mfderiv IM IM (a.action l) (s z) : E→L[ℝ]E)=Q l := hCenter.symm ▸ rfl
    have h' : (J l).comp (actualTubeLeftJet (D:=D₀) (Y:=Y₀) z l)=(Q l).comp (J 1) :=
      h.trans (congrArg (fun K : E→L[ℝ]E↦K.comp (J 1)) hQ)
    exact congrArg (fun V : (D₀×Y₀)→L[ℝ]E↦V w) h'
  refine ⟨c,hz,hC,hCtr,V,C,hV,hzV,hInv,hSrc,hTgt,hEqui,hTinv,
    fun l↦⟨hCeq l,hOrbit l⟩,?_⟩
  intro l u v x y
  change B (C (l,z)) (J l (actualTubeLeftJetEquiv (D:=D₀) (Y:=Y₀) z l (u,S x)))
    (J l (actualTubeLeftJetEquiv (D:=D₀) (Y:=Y₀) z l (v,S y)))=_
  rw [hCeq,hNat,hNat,hJ,hJ]
  exact (hL l p _ _).trans (hPair u v x y)

variable [CompleteSpace E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [T2Space M]

/-- Original Hamiltonian data give an actual compact invariant tube
with the derived signed tensor on the ENTIRE zero orbit. This is a
first-jet theorem, not an asserted symplectomorphism off the orbit. -/
theorem exists_actualMarkedOriginalWholeOrbitSignedTube
    (ψ : SmoothAction D G E M) (a : SmoothAction D₀ L₀ E M)
    (p : M) (hp : ∀ g : G,ψ.action g p=p) (B : M→BilinForm ℝ E) (hn : (B p).Nondegenerate)
    (ha : (B p).IsAlt)
    (hComm : ∀ (g : G)(l : L₀)(x : M),ψ.action g (a.action l x)=a.action l (ψ.action g x))
    (hInj : Injective (fun l : L₀↦a.action l p))
    (hB : ∀ (g : G)(u v : E),B p (fixedTangentRepresentation ψ p hp g u) (fixedTangentRepresentation ψ p hp g v)=B p u v)
    (H : D₀→M→ℝ) (hH : ∀ v : D₀,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (H v))
    (hInv : ∀ (v : D₀)(l : L₀),H v (a.action l p)=H v p)
    (hHam : ∀ (v : D₀)(w : E),(mfderiv IM 𝓘(ℝ,ℝ) (H v) p : E→L[ℝ]ℝ) w=B p (((OJ) a p) v) w)
    (hL : ∀ (l : L₀)(m : M)(u v : E),
      let J : E→L[ℝ]E := mfderiv IM IM (a.action l) m
      B (a.action l m) (J u) (J v)=B m u v) :
    ∃ (W₀ T₀ : Submodule ℝ E)(hT : IsCompl T₀ ((B p).orthogonal ((OJ) a p).toLinearMap.range))
      (hTWd : Disjoint T₀ W₀)(hO : Injective ((OJ) a p)),
      ((OJ) a p).toLinearMap.range⊔W₀=(B p).orthogonal ((OJ) a p).toLinearMap.range ∧ ((B p).restrict W₀).Nondegenerate ∧
      (∀ (g : G)(w : W₀),fixedTangentRepresentation ψ p hp g w.val∈W₀) ∧
      (∀ (g : G)(t : T₀),fixedTangentRepresentation ψ p hp g t.val=t.val) ∧
      ActualMarkedWholeOrbitSignedTube (K:=K) (D:=D) (E:=E) (G:=G) (M:=M) ψ a p hp B hn W₀ T₀ hT hTWd hO := by
  obtain ⟨W₀,T₀,hT,hDis,hO,hUW,_hUd,hND,_hTT,_hTW,hW,hTfix,hTube,hPair⟩ :=
    exists_actualMarkedOriginalHamiltonianTube ψ a p hp (B p) hn ha hComm hInj hB H hH hInv hHam
  exact ⟨W₀,T₀,hT,hDis,hO,hUW,hND,hW,hTfix,
    actualMarkedWholeOrbitSignedTube_of_tube ψ a p hp B hn W₀ T₀ hT hDis hO hTube hL hPair⟩

end CannasHarness.Chapter28ActualMarkedWholeOrbitSignedJet
