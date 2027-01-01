module

public import TestSupport.Numerical.Program
public import Verified.Reflect.Command

@[expose] public section

namespace Performance.Numerical

set_option verified_compile.alignedNative true in
verified_compile reuse := [normInto32, linearInto32]

#print axioms reuse.normInto32.trapFree
#print axioms reuse.linearInto32.trapFree

end Performance.Numerical
