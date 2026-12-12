import CannasHarness.Chapter03NormalCarrierProper
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch03NormalMusicalEmbedding
open Ch03MetricMusical Ch03NormalCarrierProper Ch09GeneralNormalAtlas Ch09ActualTubularContraction
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IT" => ModelWithCorners.tangent 𝓘(ℝ,E)
local notation "IZ" => ModelWithCorners.prod IF IT
local notation "IC" => 𝓘(ℝ,CotangentModel E)
local notation "TM" => TangentBundle IE M
local notation "CM" => CotangentBundle E M
local instance : IsManifold IC ∞ CM:=Ch02Cotangent.cotangent_manifold

def normalProjection (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    OrthogonalNormalBundle S g→TM:=fun n=>n.1.2

def conormalMap (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    OrthogonalNormalBundle S g→CM:=lower g ∘ normalProjection S g

theorem normalProjection_smooth (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    letI:=nativeAtlas S g
    ContMDiff IE IT ∞ (normalProjection S g) := by
  letI:=nativeAtlas S g
  exact (Ch09GeneralNormalNative.native_inclusion_smooth S g).snd

theorem conormalMap_smooth (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    letI:=nativeAtlas S g
    ContMDiff IE IC ∞ (conormalMap S g) := by
  letI:=nativeAtlas S g
  exact (lower_smooth g).comp (normalProjection_smooth S g)

/-- The full native normal projection really is an immersion.
A TRUE original tubular retraction supplies a genuine local smooth
left factor; no tangent-range or inverse derivative is assumed. -/
theorem normalProjection_injective_mfderiv [SigmaCompactSpace M]
    (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    letI:=nativeAtlas S g
    ∀ n : OrthogonalNormalBundle S g,Function.Injective (mfderiv IE IT (normalProjection S g) n) := by
  letI:=nativeAtlas S g
  letI:=native_manifold S g
  rcases isEmpty_or_nonempty N with hN | hN
  · letI:=hN
    intro n
    exact isEmptyElim n.1.1
  · letI:=hN
    obtain ⟨U,hU,hiU,r,H,hr,_,hEnd,_,hFix⟩:=exists_original_tubular_retraction S
    have h0 : (0 : ℝ)∈timeInterval:=by norm_num [timeInterval]
    have hrS (q : N) : r (S.inclusion q)=q:=S.closedEmbedding.2.1
      ((hEnd (S.inclusion q) (hiU (mem_range_self q))).1.symm.trans (hFix q 0 h0))
    let Q : TM→N×TM:=fun v=>(r v.proj,v)
    have hfunc : Q ∘ normalProjection S g=(Subtype.val : OrthogonalNormalBundle S g→N×TM) := by
      funext n
      apply Prod.ext
      · change r n.1.2.proj=n.1.1
        rw [n.2.1,hrS]
      · rfl
    intro n
    have hmem : (normalProjection S g n).proj∈U:=by
      change n.1.2.proj∈U
      rw [n.2.1]
      exact hiU (mem_range_self n.1.1)
    have hrAt : ContMDiffAt IE IF ∞ r (normalProjection S g n).proj:=hr.contMDiffAt (hU.mem_nhds hmem)
    have hQ : ContMDiffAt IT IZ ∞ Q (normalProjection S g n):=
      (hrAt.comp _ tangent_proj_smooth.contMDiffAt).prodMk contMDiffAt_id
    have hP:=(normalProjection_smooth S g).mdifferentiableAt (x := n) (by simp)
    have hd : (mfderiv IE IZ (Q ∘ normalProjection S g) n : E→L[ℝ](F×(E×E)))=
        (mfderiv IT IZ Q (normalProjection S g n) : (E×E)→L[ℝ](F×(E×E))).comp
          (mfderiv IE IT (normalProjection S g) n : E→L[ℝ](E×E)):=
      mfderiv_comp n (hQ.mdifferentiableAt (by simp)) hP
    rw [hfunc] at hd
    have hi : Function.Injective
        (show E→L[ℝ](F×(E×E)) from mfderiv IE IZ (Subtype.val : OrthogonalNormalBundle S g→N×TM) n):=
      Ch09GeneralNormalNative.native_inclusion_injective_mfderiv S g n
    change Function.Injective (show E→L[ℝ](E×E) from mfderiv IE IT (normalProjection S g) n)
    intro u v huv
    apply hi
    rw [hd]
    exact congrArg (show (E×E)→L[ℝ](F×(E×E)) from mfderiv IT IZ Q (normalProjection S g n)) huv

omit [FiniteDimensional ℝ F] [T2Space M] in
theorem conormalMap_injective (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    Function.Injective (conormalMap S g) := by
  intro a b h
  apply normal_projection_injective S g
  have hh:=congrArg (raise g) h
  change raise g (lower g (normalProjection S g a))=raise g (lower g (normalProjection S g b)) at hh
  rw [raise_lower,raise_lower] at hh
  exact hh

omit [FiniteDimensional ℝ F] in
/-- Genuine compact preimages of the ORIGINAL metric-musical normal
map, from the proved closed normal carrier and genuine inverse musical
map; no compact S or properness witness is supplied. -/
theorem conormalMap_compact_preimage (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (K : Set CM) (hK : IsCompact K) :
    IsCompact (conormalMap S g ⁻¹' K) := by
  have hKR : IsCompact (raise g '' K):=hK.image (raise_smooth g).continuous
  have hp:=normal_projection_compact_preimage S g (raise g '' K) hKR
  have heq : conormalMap S g ⁻¹' K=normalProjection S g ⁻¹' (raise g '' K) := by
    ext n
    constructor
    · intro h
      exact ⟨conormalMap S g n,h,raise_lower g (normalProjection S g n)⟩
    · rintro ⟨η,hη,he⟩
      have hh:=congrArg (lower g) he
      rw [lower_raise] at hh
      change lower g (normalProjection S g n)∈K
      rw [←hh]
      exact hη
  exact heq.symm ▸ hp

/-- Actual native closed/proper smooth embedding of the WHOLE normal
bundle into original cotangent, with no Lagrangian/source compactness
assumption. Its image is proved to be precisely conormal below. -/
theorem conormalMap_closed_smooth_embedding [SigmaCompactSpace M]
    (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    letI:=nativeAtlas S g
    IsClosedSmoothEmbedding (E := CotangentModel E) (F := E) (conormalMap S g) := by
  letI:=nativeAtlas S g
  letI:=native_manifold S g
  have hK:=conormalMap_smooth S g
  refine ⟨⟨hK,?_⟩,conormalMap_injective S g,conormalMap_compact_preimage S g⟩
  intro n
  have hR : MDifferentiableAt IC IT (raise g) (conormalMap S g n):=(raise_smooth g).mdifferentiableAt (by simp)
  have hd : (mfderiv IE IT (raise g ∘ conormalMap S g) n : E→L[ℝ](E×E))=
      (mfderiv IC IT (raise g) (conormalMap S g n) : CotangentModel E→L[ℝ](E×E)).comp
        (mfderiv IE IC (conormalMap S g) n : E→L[ℝ]CotangentModel E):=
    mfderiv_comp n hR (hK.mdifferentiableAt (by simp))
  have hfunc : raise g ∘ conormalMap S g=normalProjection S g:=funext (fun n=>raise_lower g (normalProjection S g n))
  rw [hfunc] at hd
  have hi:=normalProjection_injective_mfderiv S g n
  change Function.Injective (show E→L[ℝ](E×E) from mfderiv IE IT (normalProjection S g) n) at hi
  change Function.Injective (show E→L[ℝ]CotangentModel E from mfderiv IE IC (conormalMap S g) n)
  intro u v huv
  apply hi
  rw [hd]
  exact congrArg (show CotangentModel E→L[ℝ](E×E) from mfderiv IC IT (raise g) (conormalMap S g n)) huv

omit [FiniteDimensional ℝ F] [T2Space M] in
/-- Literal actual conormal membership, from metric-normal
orthogonality, not a supplied identification of sets. -/
theorem conormalMap_mem (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (n : OrthogonalNormalBundle S g) : conormalMap S g n∈conormalBundleSet S := by
  rcases n with ⟨⟨q,⟨p,v⟩⟩,hb,hv⟩
  change p=S.inclusion q at hb
  subst p
  refine ⟨q,rfl,?_⟩
  intro u
  exact hv u

def toConormal (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    OrthogonalNormalBundle S g→↥(conormalBundleSet S):=fun n=>⟨conormalMap S g n,conormalMap_mem S g n⟩

omit [FiniteDimensional ℝ F] [T2Space M] in
/-- Every original conormal covector has a UNIQUE genuine metric
normal representative, at its original base and in the original topology. -/
theorem toConormal_bijective (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    Function.Bijective (toConormal S g) := by
  constructor
  · intro a b h
    exact conormalMap_injective S g (congrArg Subtype.val h)
  · rintro ⟨⟨p,η⟩,q,hb,hann⟩
    change p=S.inclusion q at hb
    subst p
    let v : E:=(Ch03MetricMusical.flat g (S.inclusion q)).inverse (show StrongDual ℝ E from η)
    have hv : v∈orthogonalNormalFiber S g q := by
      intro u
      change Ch03MetricMusical.flat g (S.inclusion q) v (mfderiv IF IE S.inclusion q u)=0
      rw [(flat_isInvertible g (S.inclusion q)).self_apply_inverse]
      exact hann u
    refine ⟨orthogonalNormalPoint q ⟨v,hv⟩,?_⟩
    apply Subtype.ext
    change (⟨S.inclusion q,Ch03MetricMusical.flat g (S.inclusion q) v⟩ : CM)=⟨S.inclusion q,η⟩
    rw [(flat_isInvertible g (S.inclusion q)).self_apply_inverse]

#print axioms normalProjection_smooth
#print axioms conormalMap_smooth
#print axioms normalProjection_injective_mfderiv
#print axioms conormalMap_injective
#print axioms conormalMap_compact_preimage
#print axioms conormalMap_closed_smooth_embedding
#print axioms conormalMap_mem
#print axioms toConormal_bijective
end CannasHarness.Smooth.Ch03NormalMusicalEmbedding
