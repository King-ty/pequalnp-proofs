import Mathlib
import PEqualNP.Outside.pnp34f01ea9_spantop
import PEqualNP.Outside.pnp34f01ea9_fit_linear

/- Assembly skeleton: instantiate generic_branch_of_certs with the linear
   fit instance.  Signatures pinned from #check (keep at top while editing). -/

namespace OG.SpanTopCerts

open OG.Run OG.Words OG.I1 OG.Degen OG.SpanTop

#check @SpanTop.span_top_of_certs
#check @SpanTop.generic_branch_of_certs
#check @SpanTop.rejects9
#check @SpanTop.c2F
#check @Fwv_bind_0
#check @certs_valid
#check @certK
#check @rejects9_hsub

/-- The 9 subset words of the linear fit instance, as `L` lists (matching
rejects9's insert order of `c2F Amat Bmat vx vy`). -/
def words9 : Fin 9 → List L := ![[(none, false)], [(some 1, false)], [(some 0, false)],
  [(none, false), (some 2, false)], [(none, false), (some 2, true)],
  [(none, false), (some 1, false)], [(none, false), (some 1, true)],
  [(none, false), (some 0, false)], [(none, false), (some 0, true)]]

end OG.SpanTopCerts
