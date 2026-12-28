// The only part of the component library that the testbench needs, so that the self-test runs without it.
interface MCHost_ifc#(type a, type d);
  method Action req(a addr);
  method ActionValue#(d) resp();
endinterface
